import Cases.N1_29
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_29_2400 : gapC PR1_29 3650 2923 U1_29 2400 833 = true := by decide +kernel
theorem r1_29 : rightC 451 2064 PR1_29 3650 2923 U1_29 639 33674 1842 = true := by decide +kernel
end K8
