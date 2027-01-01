import Cases.N1_16
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_16_3469 : gapC PR1_16 4000 2979 U1_16 3469 1153 = true := by decide +kernel
theorem g1_16_4622 : gapC PR1_16 4000 2979 U1_16 4622 1047 = true := by decide +kernel
end K8
