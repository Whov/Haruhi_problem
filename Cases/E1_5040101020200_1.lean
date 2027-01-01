import Cases.N1_5040101020200
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_5040101020200_0 : gapC PR1_5040101020200 4000 3035 U1_5040101020200 0 629 = true := by decide +kernel
theorem h1_5040101020200 : headC INV 769 451 1 true p1_5040101020200 PR1_5040101020200 4000 3035 2373 U1_5040101020200 478 5035 2818800 50609 = true := by decide +kernel
end K8
