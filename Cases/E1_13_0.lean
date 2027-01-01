import Cases.N1_13
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_13_346 : gapC PR1_13 3945 3287 U1_13 346 555 = true := by decide +kernel
theorem r1_13 : rightC 451 2064 PR1_13 3945 3287 U1_13 188 81828 1967 = true := by decide +kernel
end K8
