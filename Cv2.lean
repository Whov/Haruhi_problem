import Ct
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ca2 : covA 71 360 200 [29, 27, 29, 29, 29, 27, 29, 29, 29] lc2 = true := by decide +kernel
theorem ca6 : covA 71 360 200 [29, 29, 27, 29, 29, 29, 26] lc6 = true := by decide +kernel
theorem ca10 : covA 71 360 200 [29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 23] lc10 = true := by decide +kernel
theorem ca14 : covA 71 360 200 [29, 29, 27, 29, 29, 29, 27, 29] lc14 = true := by decide +kernel
theorem ca18 : covA 71 360 200 [29, 29, 29, 27, 27, 29, 29] lc18 = true := by decide +kernel
theorem ca22 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27] lc22 = true := by decide +kernel
theorem ca26 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 26, 29, 29, 29, 26] lc26 = true := by decide +kernel
theorem ca30 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 21, 29, 29, 29, 27, 23, 26, 29, 29, 29, 26, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 29, 29, 26, 29, 29, 29, 27] lc30 = true := by decide +kernel
theorem ca34 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 25, 10, 29, 29, 27, 29, 29, 29, 26, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 29, 29, 26, 29, 29, 29, 27, 29] lc34 = true := by decide +kernel
theorem ca38 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 26, 29, 29, 8, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 26, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 27, 29, 29, 29, 27, 29, 29] lc38 = true := by decide +kernel
theorem ca42 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27] lc42 = true := by decide +kernel
theorem ca46 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27] lc46 = true := by decide +kernel
theorem ca50 : covA 71 360 200 [29, 29, 29, 27] lc50 = true := by decide +kernel
end N7
