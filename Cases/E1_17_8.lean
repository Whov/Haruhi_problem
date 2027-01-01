import Cases.N1_17
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_17_2433 : gapC PR1_17 3440 2794 U1_17 2433 756 = true := by decide +kernel
theorem g1_17_423 : gapC PR1_17 3440 2794 U1_17 423 112 = true := by decide +kernel
end K8
