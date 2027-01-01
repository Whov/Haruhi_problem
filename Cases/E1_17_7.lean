import Cases.N1_17
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_17_1120 : gapC PR1_17 3440 2794 U1_17 1120 615 = true := by decide +kernel
theorem g1_17_5380 : gapC PR1_17 3440 2794 U1_17 5380 380 = true := by decide +kernel
end K8
