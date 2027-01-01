import Cases.N1_26
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_26_1772 : gapC PR1_26 3650 2983 U1_26 1772 727 = true := by decide +kernel
theorem r1_26 : rightC 451 2064 PR1_26 3650 2983 U1_26 639 33734 4432 = true := by decide +kernel
end K8
