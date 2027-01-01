import Cases.N1_20
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_20_1698 : gapC PR1_20 3945 3176 U1_20 1698 1986 = true := by decide +kernel
theorem r1_20 : rightC 451 2064 PR1_20 3945 3176 U1_20 188 105997 699 = true := by decide +kernel
theorem g1_20_5647 : gapC PR1_20 3945 3176 U1_20 5647 113 = true := by decide +kernel
end K8
