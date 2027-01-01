import Cases.N1_19
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_19_1062 : gapC PR1_19 4000 2990 U1_19 1062 935 = true := by decide +kernel
theorem h1_19 : headC INV 769 451 1 true p1_19 PR1_19 4000 2990 0 U1_19 188 4234 2913600 49391 = true := by decide +kernel
end K8
