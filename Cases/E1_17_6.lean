import Cases.N1_17
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_17_3925 : gapC PR1_17 3440 2794 U1_17 3925 765 = true := by decide +kernel
theorem r1_17 : rightC 451 2064 PR1_17 3440 2794 U1_17 188 23275 1441 = true := by decide +kernel
end K8
