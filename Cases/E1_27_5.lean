import Cases.N1_27
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_27_286 : gapC PR1_27 3440 2558 U1_27 286 158 = true := by decide +kernel
theorem r1_27 : rightC 451 2064 PR1_27 3440 2558 U1_27 188 23039 1736 = true := by decide +kernel
end K8
