import Cases.N1_27
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_27_1367 : gapC PR1_27 3440 2558 U1_27 1367 576 = true := by decide +kernel
theorem g1_27_0 : gapC PR1_27 3440 2558 U1_27 0 156 = true := by decide +kernel
end K8
