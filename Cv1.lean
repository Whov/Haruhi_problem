import Ct
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ca1 : covA 71 360 200 [29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 29] lc1 = true := by decide +kernel
theorem ca5 : covA 71 360 200 [29, 29, 27, 29, 29, 27, 29, 29, 29, 27] lc5 = true := by decide +kernel
theorem ca9 : covA 71 360 200 [29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 26] lc9 = true := by decide +kernel
theorem ca13 : covA 71 360 200 [29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27] lc13 = true := by decide +kernel
theorem ca17 : covA 71 360 200 [29, 29, 29, 27, 21, 29, 29, 29, 27, 29, 29] lc17 = true := by decide +kernel
theorem ca21 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 8, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 29, 29] lc21 = true := by decide +kernel
theorem ca25 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 26, 5] lc25 = true := by decide +kernel
theorem ca29 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 10] lc29 = true := by decide +kernel
theorem ca33 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 25, 5, 29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 26, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 27, 29, 29, 29, 27, 29, 29] lc33 = true := by decide +kernel
theorem ca37 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 26, 29, 28, 3, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 26, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 27, 29, 29, 29, 27, 29, 29] lc37 = true := by decide +kernel
theorem ca41 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 26] lc41 = true := by decide +kernel
theorem ca45 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 29] lc45 = true := by decide +kernel
theorem ca49 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27] lc49 = true := by decide +kernel
end N7
