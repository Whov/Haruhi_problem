import Cases.N1_19
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_19_400 : gapC PR1_19 4000 2990 U1_19 400 200 = true := by decide +kernel
theorem g1_19_195 : gapC PR1_19 4000 2990 U1_19 195 205 = true := by decide +kernel
end K8
