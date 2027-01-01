import Cases.N1_23
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_23_1083 : gapC PR1_23 4000 3042 U1_23 1083 1163 = true := by decide +kernel
theorem r1_23 : rightC 451 2064 PR1_23 4000 3042 U1_23 639 50043 756 = true := by decide +kernel
end K8
