import Cases.N1_16
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_16_2525 : gapC PR1_16 4000 2979 U1_16 2525 944 = true := by decide +kernel
theorem g1_16_207 : gapC PR1_16 4000 2979 U1_16 207 220 = true := by decide +kernel
end K8
