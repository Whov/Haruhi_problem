import Cases.N1_2
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_2_340 : gapC PR1_2 4035 3189 U1_2 340 311 = true := by decide +kernel
theorem h1_2 : headC INV 769 451 1 true p1_2 PR1_2 4035 3189 0 U1_2 1090 3370 2936670 52420 = true := by decide +kernel
end K8
