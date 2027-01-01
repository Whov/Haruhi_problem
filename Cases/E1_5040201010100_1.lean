import Cases.N1_5040201010100
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem r1_5040201010100_0 : S1_5040201010100_0.all (fun s => rightC 451 2064 PR1_5040201010100 3945 2935 s.1 s.2.1 s.2.2.1 s.2.2.2) = true := by decide +kernel
theorem h1_5040201010100 : headC INV 769 451 1 true p1_5040201010100 PR1_5040201010100 3945 2935 1801 U1_5040201010100 27 2890 2725420 103937 = true := by decide +kernel
theorem g1_5040201010100_3959 : gapC PR1_5040201010100 3945 2935 U1_5040201010100 3959 1801 = true := by decide +kernel
end K8
