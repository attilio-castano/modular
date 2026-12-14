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

// Closed structural reader for the mo-opt reduction fusion experiment.
// Operation order numbers sites by kind. SSA identity determines every edge.

#include "FusionProjection.h"
#include "GraphCompiler/MAPDialect/Dialect/MAPOps.h"
#include "GraphCompiler/MODialect/MOOps.h"
#include "GraphCompiler/MODialect/MOTypes.h"
#include "GraphCompiler/MOGGDialect/MOGGOps.h"
#include "Mojo/KGENDialect/KGENAttrs.h"
#include "mlir/IR/BuiltinOps.h"
#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/STLExtras.h"

#include <iterator>
#include <limits>
#include <utility>

using namespace M;
using namespace mlir;

namespace {

constexpr llvm::StringLiteral monoid = "builtin_kernels.monoids.ArgMax";
constexpr llvm::StringLiteral widen = "builtin_kernels.elementwise.Cast";

bool field(Attribute attr, StringRef name, StringRef param) {
  auto output = dyn_cast<MOGG::KernelReductionOutputAttr>(attr);
  if (!output || output.getName().getValue() != name)
    return false;
  auto ref = dyn_cast<KGEN::ParamDeclRefAttr>(
      KGEN::SugarAttr::strip(output.getDtype()));
  return ref && ref.getName().strref() == param;
}

bool parameters(ArrayAttr params, ArrayRef<StringRef> names) {
  if (!params || params.size() != names.size())
    return false;
  for (auto [attr, name] : llvm::zip(params, names)) {
    auto param = dyn_cast<KGEN::ParamDeclAttr>(attr);
    if (!param || param.getName().getValue() != name)
      return false;
  }
  return true;
}

bool castSignature(ArrayAttr params, StringRef dtype) {
  if (!params || params.size() != 1)
    return false;
  auto dict = dyn_cast<DictionaryAttr>(params[0]);
  if (!dict || dict.size() != 2)
    return false;
  auto element = dict.getAs<KGEN::ParamDeclRefAttr>("dtype");
  auto size = dict.getAs<KGEN::ParamDeclRefAttr>("size");
  return element && element.getName().getValue() == dtype && size &&
         size.getName().getValue() == "width";
}

// Trust the two builtins under their ordinary registrations, with no
// overrides. In particular, a pair of si32 results is not enough to
// distinguish the score from the index.
bool declarations(MOGG::KernelDeclOp castDecl, MOGG::KernelDeclOp foldDecl) {
  if (!castDecl || !foldDecl || castDecl.getSymName() != widen ||
      foldDecl.getSymName() != monoid ||
      castDecl.getRegistration() != "mo.cast" ||
      foldDecl.getRegistration() != "mo.reduce.arg_max" ||
      castDecl.getIsUserDefined() || foldDecl.getIsUserDefined() ||
      castDecl->getAttrs().size() != 5 || foldDecl->getAttrs().size() != 5)
    return false;
  auto castFn = castDecl.getElementwiseAttr();
  auto reduction = foldDecl.getReductionAttr();
  if (!castFn || !reduction || !castDecl.getStructParams().empty() ||
      !parameters(foldDecl.getStructParams(), {"dtype", "index_dtype", "W"}) ||
      reduction.getWidthParam().getValue() != "W" ||
      !parameters(castFn.getParams(), {"dtype", "out_dtype", "width"}) ||
      !castSignature(castFn.getArgParams(), "dtype") ||
      !castSignature(castFn.getResultParams(), "out_dtype") ||
      !castFn.getTensorArgContracts().empty())
    return false;
  auto outputs = reduction.getOutputs();
  return outputs.size() == 2 &&
         field(outputs[0], "acc_values", "dtype") &&
         field(outputs[1], "acc_indices", "index_dtype");
}

struct Types {
  MO::TensorType input, index, wide;
};

bool unary(auto op, MO::TensorType input, MO::TensorType result) {
  if (!op || op.getInputs().size() != 1 ||
      op.getInputs()[0].getType() != input ||
      op.getNumResults() != 1 || op.getResult(0).getType() != result ||
      op.getInputChain() || op.getHasReadEffect() || op.getHasWriteEffect() ||
      op.getDispatch() != MOGG::DispatchKind::Deferred ||
      !op.getBody().hasOneBlock())
    return false;
  Block &body = op.getBody().front();
  return body.getNumArguments() == 3 &&
         body.getArgument(0).getType() == input &&
         body.getArgument(1).getType() == result;
}

// Follow a region input back to the enclosing operand. Reject captures,
// output arguments and loads indexed by anything but the required coordinate.
Value loadedInput(auto op, MAP::LoadOp load, Value coordinate) {
  if (!load || load.getIndex() != coordinate ||
      !load->getDiscardableAttrDictionary().empty())
    return {};
  auto arg = dyn_cast<BlockArgument>(load.getTensor());
  if (!arg || arg.getOwner() != &op.getBody().front() ||
      arg.getArgNumber() >= op.getInputs().size())
    return {};
  return op.getInputs()[arg.getArgNumber()];
}

bool writes(MAP::StoreOp store, Value output, Value coordinate) {
  return store && store.getTensor() == output &&
         store.getIndex() == coordinate &&
         store->getDiscardableAttrDictionary().empty();
}

bool widening(MAP::CallElementwiseOp call, Value coordinate,
              MAP::StoreOp store) {
  return call && call.getCallee() == widen && !call.getParamsAttr() &&
         call.getIndex() == coordinate && call.getArgs().size() == 1 &&
         call.getArgs()[0].getType().isSignedInteger(32) &&
         call.getResult().getType().isSignedInteger(64) &&
         store.getValue() == call.getResult() &&
         call->getDiscardableAttrDictionary().empty();
}

using Sites = llvm::DenseMap<Value, int32_t>;

bool identify(Value value, const Sites &sites, int32_t &id) {
  auto it = sites.find(value);
  if (it == sites.end())
    return false;
  id = it->second;
  return true;
}

// Emit [source, loaded source, actual result number, evidence...].
bool row(MAP::IterRowwiseOp op, const Types &types, const Sites &inputs,
         bool fused, int32_t *out) {
  if (!unary(op, types.input, fused ? types.wide : types.index) ||
      op.getShape() != types.input.getShape() || op.getAxis() != 1)
    return false;
  Block &body = op.getBody().front();
  if (!llvm::hasNItems(body, fused ? 3 : 2))
    return false;
  auto fold = dyn_cast<MAP::IterReduceOp>(body.front());
  auto store = dyn_cast<MAP::StoreOp>(body.back());
  if (!fold || fold.getMonoid() != monoid || fold.getNumResults() != 2 ||
      fold.getResult(0).getType() != types.input.getElementType() ||
      !fold.getResult(1).getType().isSignedInteger(32) ||
      !fold->getDiscardableAttrDictionary().empty() ||
      !fold.getBody().hasOneBlock() ||
      !writes(store, op.getOutputBlockArgs()[0], op.getRowArg()))
    return false;

  Block &inner = fold.getBody().front();
  if (inner.getNumArguments() != 1 || !llvm::hasNItems(inner, 2))
    return false;
  auto load = dyn_cast<MAP::LoadOp>(inner.front());
  auto yield = dyn_cast<MAP::YieldOp>(inner.back());
  if (!load || !yield || yield->getNumOperands() != 1 ||
      yield->getOperand(0) != load.getResult() ||
      !yield->getDiscardableAttrDictionary().empty() ||
      !identify(op.getInputs()[0], inputs, out[0]) ||
      !identify(loadedInput(op, load, inner.getArgument(0)), inputs, out[1]))
    return false;

  Value selected = store.getValue();
  if (fused) {
    auto call = dyn_cast<MAP::CallElementwiseOp>(*std::next(body.begin()));
    if (!widening(call, op.getRowArg(), store))
      return false;
    selected = call.getArgs()[0];
  }
  auto result = dyn_cast<OpResult>(selected);
  if (!result || result.getOwner() != fold.getOperation())
    return false;
  out[2] = result.getResultNumber();

  auto attrs = op->getDiscardableAttrDictionary();
  auto evidence = attrs.getAs<DenseI32ArrayAttr>(
      fused ? "map.fold_forwarding" : "map.fold_owners");
  if (attrs.size() != 1 || !evidence || evidence.size() != (fused ? 3 : 2))
    return false;
  llvm::copy(evidence.asArrayRef(), out + 3);
  return true;
}

bool consumer(MAP::IterElementwiseOp op, const Types &types,
              const Sites &stores, int32_t *out) {
  if (!unary(op, types.index, types.wide) ||
      op.getShape() != types.wide.getShape() ||
      !op->getDiscardableAttrDictionary().empty())
    return false;
  Block &body = op.getBody().front();
  if (!llvm::hasNItems(body, 3))
    return false;
  Value index = body.getArgument(2);
  auto load = dyn_cast<MAP::LoadOp>(body.front());
  auto call = dyn_cast<MAP::CallElementwiseOp>(*std::next(body.begin()));
  auto store = dyn_cast<MAP::StoreOp>(body.back());
  return writes(store, op.getOutputBlockArgs()[0], index) &&
         widening(call, index, store) && load &&
         call.getArgs()[0] == load.getResult() &&
         identify(op.getInputs()[0], stores, out[0]) &&
         identify(loadedInput(op, load, index), stores, out[1]);
}

bool project(ModuleOp module, bool fused, FusionProjection &words) {
  Block &top = *module.getBody();
  if (!module->getAttrs().empty() || !llvm::hasNItems(top, 3))
    return false;
  auto graph = dyn_cast<MO::GraphOp>(top.front());
  if (!graph || graph.getSymName() != "narrow" || graph.getIsSubgraph() ||
      graph.getIsDeviceGraph() || !graph.getInputParameters().empty() ||
      !graph.getResultParameters().empty() || !graph.getBody().hasOneBlock() ||
      !graph->getDiscardableAttrDictionary().empty() ||
      !declarations(dyn_cast<MOGG::KernelDeclOp>(*std::next(top.begin())),
                    dyn_cast<MOGG::KernelDeclOp>(top.back())))
    return false;
  Block &body = graph.getBody().front();
  if (body.getNumArguments() == 0 || body.empty())
    return false;
  auto output = dyn_cast<MO::OutputOp>(body.back());
  if (!output || !output.getParameters().empty() ||
      !output->getDiscardableAttrDictionary().empty())
    return false;

  // Keep the numbering of each kind independent. A consumer can be
  // interleaved with rows or appear after them.
  SmallVector<MAP::IterRowwiseOp> rows;
  SmallVector<MAP::IterElementwiseOp> casts;
  for (Operation &op : body.without_terminator()) {
    if (auto kernel = dyn_cast<MAP::IterRowwiseOp>(op))
      rows.push_back(kernel);
    else if (auto cast = dyn_cast<MAP::IterElementwiseOp>(op))
      casts.push_back(cast);
    else
      return false;
  }
  size_t inputsCount = body.getNumArguments();
  size_t k = rows.size();
  size_t n = output->getNumOperands();
  constexpr size_t maxId = std::numeric_limits<int32_t>::max();
  if (!k || !n || inputsCount > maxId || k > maxId || n > maxId ||
      casts.size() != (fused ? 0 : k))
    return false;

  auto input = dyn_cast<MO::TensorType>(body.getArgument(0).getType());
  if (!input)
    return false;
  Sites inputs;
  for (auto [i, arg] : llvm::enumerate(body.getArguments())) {
    if (arg.getType() != input)
      return false;
    inputs[arg] = i;
  }
  auto score = input.getElementType();
  if ((!score.isF32() && !score.isSignedInteger(32)) ||
      input != MO::TensorType::get({4, 16}, score))
    return false;
  int32_t tag = score.isF32() ? 0 : 1;
  // v3 carries the three cardinalities followed by the v2 record layout.
  if (fused) {
    if (words[0] != int32_t(inputsCount) || words[1] != int32_t(k) ||
        words[2] != int32_t(n) || words[3] != tag)
      return false;
  } else {
    words = {int32_t(inputsCount), int32_t(k), int32_t(n), tag};
    words.resize(4 + 13 * k + 2 * n);
  }
  auto integer = [&](unsigned width) {
    auto type =
        IntegerType::get(module.getContext(), width, IntegerType::Signed);
    return MO::TensorType::get({4, 1}, type);
  };
  Types types{input, integer(32), integer(64)};

  Sites results;
  for (auto [i, kernel] : llvm::enumerate(rows)) {
    int32_t *site = &words[4 + 13 * i];
    if (!row(kernel, types, inputs, fused, site + (fused ? 7 : 0)))
      return false;
    results[kernel.getResult(0)] = i;
  }
  if (!fused) {
    Sites stores = std::move(results);
    results.clear();
    for (auto [i, cast] : llvm::enumerate(casts)) {
      if (!consumer(cast, types, stores, &words[9 + 13 * i]))
        return false;
      results[cast.getResult(0)] = i;
    }
  }
  size_t start = 4 + 13 * k + (fused ? n : 0);
  for (auto [j, operand] : llvm::enumerate(output->getOperands()))
    if (!identify(operand, results, words[start + j]))
      return false;
  return true;
}

} // namespace

bool M::projectFusion(ModuleOp original, ModuleOp candidate,
                      FusionProjection &words) {
  return project(original, false, words) && project(candidate, true, words);
}
