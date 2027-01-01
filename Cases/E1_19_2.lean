import Cases.N1_19
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_19_4852 : gapC PR1_19 4000 2990 U1_19 4852 866 = true := by decide +kernel
theorem g1_19_5718 : gapC PR1_19 4000 2990 U1_19 5718 42 = true := by decide +kernel
end K8
