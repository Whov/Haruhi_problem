import Cases.N1_29
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_29_362 : gapC PR1_29 3650 2923 U1_29 362 189 = true := by decide +kernel
theorem h1_29 : headC INV 769 451 1 true p1_29 PR1_29 3650 2923 0 U1_29 639 1842 2670250 33674 = true := by decide +kernel
end K8
