import Cases.N1_14
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem g1_14_3969 : gapC PR1_14 3440 3248 U1_14 3969 665 = true := by decide +kernel
theorem g1_14_150_6_7 : gapP PR1_14 3440 3248 U1_14 150 6 [34, 34, 34, 34, 32, 34, 34] 51539607551 = true := by decide +kernel
theorem g1_14_150_6_3 : gapP PR1_14 3440 3248 U1_14 150 6 [34, 34, 34] 51539607551 = true := by decide +kernel
end K8
