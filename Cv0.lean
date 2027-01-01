import Ct
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ca0 : covA 71 360 200 [29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29] lc0 = true := by decide +kernel
theorem ca4 : covA 71 360 200 [29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 23, 8, 29, 29] lc4 = true := by decide +kernel
theorem ca8 : covA 71 360 200 [29, 29, 27, 29, 29, 29, 27, 29, 29, 27] lc8 = true := by decide +kernel
theorem ca12 : covA 71 360 200 [29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 19, 29, 29, 29, 27] lc12 = true := by decide +kernel
theorem ca16 : covA 71 360 200 [29, 29, 29, 26, 29, 29, 29] lc16 = true := by decide +kernel
theorem ca20 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 27, 29, 29, 29, 26, 3, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 29, 29] lc20 = true := by decide +kernel
theorem ca24 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 27] lc24 = true := by decide +kernel
theorem ca28 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 26] lc28 = true := by decide +kernel
theorem ca32 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 27, 29, 29, 29, 27] lc32 = true := by decide +kernel
theorem ca36 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 26, 10, 29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 26, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 27, 29, 29, 29, 27, 29, 29] lc36 = true := by decide +kernel
theorem ca40 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 26, 29] lc40 = true := by decide +kernel
theorem ca44 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 29, 7, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 29, 26] lc44 = true := by decide +kernel
theorem ca48 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 29] lc48 = true := by decide +kernel
theorem ca52 : covF 71 360 200 lc52 = true := by decide +kernel
end N7
