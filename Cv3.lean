import Ct
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ca3 : covA 71 360 200 [29, 27, 29, 29] lc3 = true := by decide +kernel
theorem ca7 : covA 71 360 200 [29, 29, 27, 29, 29, 29, 27, 21, 29, 29, 29, 26, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 29, 29, 26, 29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27] lc7 = true := by decide +kernel
theorem ca11 : covA 71 360 200 [29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 19, 29, 29, 29, 27, 29, 29, 29, 27, 27, 29, 29, 29, 27, 29, 29, 27, 29, 29, 27, 27, 29, 29, 27, 29, 29, 29] lc11 = true := by decide +kernel
theorem ca15 : covA 71 360 200 [29, 29, 27, 29, 29, 29, 27] lc15 = true := by decide +kernel
theorem ca19 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 26] lc19 = true := by decide +kernel
theorem ca23 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 27, 29, 29] lc23 = true := by decide +kernel
theorem ca27 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 26, 29] lc27 = true := by decide +kernel
theorem ca31 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 21, 29, 29, 29] lc31 = true := by decide +kernel
theorem ca35 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 25] lc35 = true := by decide +kernel
theorem ca39 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 26, 29, 29] lc39 = true := by decide +kernel
theorem ca43 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 28, 2, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 29, 26] lc43 = true := by decide +kernel
theorem ca47 : covA 71 360 200 [29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29] lc47 = true := by decide +kernel
theorem ca51 : covA 71 360 200 [29, 29] lc51 = true := by decide +kernel
end N7
