import Cases.N1_502
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_502_2325 : gapC PR1_502 4000 3044 U1_502 2325 1625 = true := by decide +kernel
theorem h1_502 : headC INV 769 451 1 true p1_502 PR1_502 4000 3044 2043 U1_502 537 1727 2897400 51688 = true := by decide +kernel
end K8
