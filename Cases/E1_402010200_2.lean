import Cases.N1_402010200
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_402010200_3794 : gapC PR1_402010200 3230 2464 U1_402010200 3794 1360 = true := by decide +kernel
theorem h1_402010200 : headC INV 769 451 1 true p1_402010200 PR1_402010200 3230 2464 1708 U1_402010200 682 150 2327500 15193 = true := by decide +kernel
end K8
