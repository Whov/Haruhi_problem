import Cases.N1_5040101020200
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_5040101020200_3054 : gapC PR1_5040101020200 4000 3035 U1_5040101020200 3054 2706 = true := by decide +kernel
theorem r1_5040101020200 : rightC 451 2064 PR1_5040101020200 4000 3035 U1_5040101020200 478 50609 5035 = true := by decide +kernel
end K8
