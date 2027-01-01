import Cases.N1_27
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_27_4018 : gapC PR1_27 3440 2558 U1_27 4018 762 = true := by decide +kernel
theorem h1_27 : headC INV 769 451 1 true p1_27 PR1_27 3440 2558 0 U1_27 188 1736 2525120 23039 = true := by decide +kernel
end K8
