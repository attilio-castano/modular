//===----------------------------------------------------------------------===//
// Copyright (c) 2026, Modular Inc. All rights reserved.
//
// Licensed under the MAX License:
// https://modular.com/legal/max-license
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
//===----------------------------------------------------------------------===//

// Opt-in experiment for mo-opt only. Use the production reduction fuser on
// a detached module and commit its body only after native Mojo admission.
// The checker path is supplied by the tool operator, never by the input IR.

#include "CheckedReductionFusion.h"
#include "FusionProjection.h"
#include "GraphCompiler/MAPDialect/Transforms/MAPTransforms.h"
#include "GraphCompiler/MODialect/MOOps.h"
#include "mlir/IR/BuiltinOps.h"
#include "mlir/IR/OwningOpRef.h"
#include "mlir/IR/Verifier.h"
#include "mlir/Pass/PassManager.h"
#include "mlir/Pass/PassRegistry.h"
#include "llvm/ADT/SmallVector.h"
#include "llvm/Support/CommandLine.h"
#include "llvm/Support/DynamicLibrary.h"
#include "llvm/Support/Path.h"

#include <cstdint>
#include <string>

namespace {

llvm::cl::opt<std::string> &getCheckerPath() {
  static llvm::cl::opt<std::string> path(
      "map-fusion-checker",
      llvm::cl::desc("Absolute path to a trusted fusion checker library"),
      llvm::cl::init(""));
  return path;
}

llvm::cl::opt<std::string> &getRequest() {
  static llvm::cl::opt<std::string> sources(
      "map-fusion-request",
      llvm::cl::desc("Ordered ArgMax input numbers requested by the caller"),
      llvm::cl::init("0,1,0"));
  return sources;
}

struct CheckedReductionFusion final
    : mlir::PassWrapper<CheckedReductionFusion,
                        mlir::OperationPass<mlir::ModuleOp>> {
  MLIR_DEFINE_EXPLICIT_INTERNAL_INLINE_TYPE_ID(CheckedReductionFusion)

  llvm::StringRef getArgument() const override {
    return "map-checked-reduction-fusion";
  }

  llvm::StringRef getDescription() const override {
    return "Experimentally admit a private MAP reduction fusion with Mojo";
  }

  // See research/verification/max/fusion/fusion.mojo. Both checks must
  // return 1. A missing or unknown result never authorizes publication.
  using Theorem = int32_t (*)();
  using CheckTyped = int32_t (*)(const int32_t *, int64_t, const int32_t *,
                                 int64_t);
  CheckTyped checkTyped = nullptr;
  llvm::SmallVector<int32_t> request;

  mlir::LogicalResult initialize(mlir::MLIRContext *context) override {
    auto loc = mlir::UnknownLoc::get(context);
    const auto &path = getCheckerPath().getValue();
    if (!llvm::sys::path::is_absolute(path))
      return mlir::emitError(loc, "expected an absolute --map-fusion-checker");

    // Never infer the request from the input or candidate graph.
    llvm::SmallVector<llvm::StringRef> fields;
    llvm::StringRef(getRequest().getValue()).split(fields, ',');
    request.clear();
    for (auto field : fields) {
      int32_t id;
      if (field.empty() || field.getAsInteger(10, id) || id < 0)
        return mlir::emitError(loc, "invalid --map-fusion-request");
      request.push_back(id);
    }

    std::string error;
    auto lib =
        llvm::sys::DynamicLibrary::getPermanentLibrary(path.c_str(), &error);
    if (!lib.isValid())
      return mlir::emitError(loc, "cannot load fusion checker: ") << error;

    auto theorem = reinterpret_cast<Theorem>(
        lib.getAddressOfSymbol("max_fusion_theorem_v1"));
    checkTyped = reinterpret_cast<CheckTyped>(
        lib.getAddressOfSymbol("max_fusion_typed_v3"));
    if (!theorem || !checkTyped)
      return mlir::emitError(loc, "missing typed fusion checker entry points");
    if (theorem() != 1)
      return mlir::emitError(loc, "fusion theorem was not admitted");
    return mlir::success();
  }

  void runOnOperation() override {
    mlir::ModuleOp original = getOperation();
    mlir::OwningOpRef<mlir::ModuleOp> candidate(original.clone());

    // runPipeline requires a descendant of the current op. The candidate
    // is deliberately detached, so give it its own pass manager.
    mlir::PassManager pm(original.getContext());
    pm.addNestedPass<M::MO::GraphOp>(M::MAP::createFuseReductions());
    if (mlir::failed(pm.run(*candidate)) ||
        mlir::failed(mlir::verify(*candidate)))
      return signalPassFailure();

    // The transaction moves only the body. Do not silently lose a change
    // to the enclosing module if the private pipeline ever grows.
    if (candidate->getLoc() != original.getLoc() ||
        (*candidate)->getAttrDictionary() != original->getAttrDictionary()) {
      original.emitError("unexpected module change during reduction fusion");
      return signalPassFailure();
    }

    M::FusionProjection words{};
    int32_t result = 2;
    if (M::projectFusion(original, *candidate, words))
      result = checkTyped(words.data(), words.size(), request.data(),
                          request.size());
    if (result != 1) {
      auto diag = original.emitError("checked reduction fusion refused: ");
      if (result == 2)
        diag << "unsupported MAP pair";
      else if (result == 3)
        diag << "replay refused";
      else if (result == 5)
        diag << "proof budget exhausted";
      else
        diag << "inconclusive checker result " << result;
      return signalPassFailure();
    }

    // Only graph bodies can change in the nested pass. Move the verified
    // operations themselves, retaining their locations and attributes.
    original.getBodyRegion().takeBody(candidate->getBodyRegion());
  }
};

} // namespace

void M::registerCheckedReductionFusion() {
  (void)getCheckerPath();
  (void)getRequest();
  mlir::PassRegistration<CheckedReductionFusion>{};
}
