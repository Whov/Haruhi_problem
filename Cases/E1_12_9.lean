import Cases.N1_12
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_12_4123 : gapC PR1_12 3307 2583 U1_12 4123 684 = true := by decide +kernel
theorem g1_12_386 : gapC PR1_12 3307 2583 U1_12 386 99 = true := by decide +kernel
end K8
