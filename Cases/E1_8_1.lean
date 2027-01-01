import Cases.N1_8
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_8_2569 : gapC PR1_8 3650 2726 U1_8 2569 1069 = true := by decide +kernel
theorem r1_8 : rightC 451 2064 PR1_8 3650 2726 U1_8 1090 34148 301 = true := by decide +kernel
end K8
