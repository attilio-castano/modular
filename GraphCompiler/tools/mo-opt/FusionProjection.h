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

#ifndef GRAPHCOMPILER_TOOLS_MO_OPT_FUSIONPROJECTION_H
#define GRAPHCOMPILER_TOOLS_MO_OPT_FUSIONPROJECTION_H

#include <vector>
#include <cstdint>

namespace mlir {
class ModuleOp;
}

namespace M {

// ABI v3, decoded in research/verification/max/fusion/model.mojo.
using FusionProjection = std::vector<int32_t>;

/// Project a complete verified module pair. Ignore the output on
/// failure. No proposed proof or caller request comes from the compiler.
bool projectFusion(mlir::ModuleOp original, mlir::ModuleOp candidate,
                   FusionProjection &words);

} // namespace M

#endif
