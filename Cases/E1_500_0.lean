import Cases.N1_500
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_500_1655 : gapC PR1_500 3945 2862 U1_500 1655 1769 = true := by decide +kernel
end K8
