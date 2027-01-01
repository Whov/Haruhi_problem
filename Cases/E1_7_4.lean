import Cases.N1_7
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_7_978 : gapC PR1_7 3650 2779 U1_7 978 808 = true := by decide +kernel
theorem r1_7 : rightC 451 2064 PR1_7 3650 2779 U1_7 188 32980 54 = true := by decide +kernel
end K8
