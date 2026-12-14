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

#ifndef GENERICML_GRAPHCOMPILER_CONVERSION_MOTOMAP_TD
#define GENERICML_GRAPHCOMPILER_CONVERSION_MOTOMAP_TD

include "mlir/Pass/PassBase.td"

def MOToMAP : Pass<"mo-to-map", "mlir::ModuleOp"> {
  let summary = "Lower `mo` dialect ops into `map` kernels.";
  let description = [{
    This pass lowers known `mo` dialect ops into one `map` kernel each,
    as the entry point of the advanced fusion pipeline.

    With emit-fold-evidence, each newly lowered reduction carries a discardable
    map.fold_owners array on its rowwise op. Entry i is zero for an internal
    fold field or one plus the output slot receiving field i. This describes
    the stores at pass exit only. Consumers must check it against the IR and
    the reduction contract before any fusion or rewriting.
  }];

  let options = [
    Option<"emitFoldEvidence", "emit-fold-evidence", "bool", "false",
           "Record reduction field publication on newly lowered rowwise ops">
  ];

  let dependentDialects = [
    "M::MO::MODialect",
    "M::MAP::MAPDialect",
  ];
}

#endif // GENERICML_GRAPHCOMPILER_CONVERSION_MOTOMAP_TD
