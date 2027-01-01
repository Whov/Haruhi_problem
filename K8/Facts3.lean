import K8.Checks
/-! The checks of the tables, by the kernel. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace K8
theorem tN0 : all (fun i => chkN (Nat.add (Nat.mul 2520 0) i)) 2520 = true := by decide +kernel
theorem tN1 : all (fun i => chkN (Nat.add (Nat.mul 2520 1) i)) 2520 = true := by decide +kernel
theorem tN2 : all (fun i => chkN (Nat.add (Nat.mul 2520 2) i)) 2520 = true := by decide +kernel
theorem tN3 : all (fun i => chkN (Nat.add (Nat.mul 2520 3) i)) 2520 = true := by decide +kernel
theorem tN4 : all (fun i => chkN (Nat.add (Nat.mul 2520 4) i)) 2520 = true := by decide +kernel
theorem tN5 : all (fun i => chkN (Nat.add (Nat.mul 2520 5) i)) 2520 = true := by decide +kernel
theorem tN6 : all (fun i => chkN (Nat.add (Nat.mul 2520 6) i)) 2520 = true := by decide +kernel
theorem tN7 : all (fun i => chkN (Nat.add (Nat.mul 2520 7) i)) 2520 = true := by decide +kernel
theorem tN8 : all (fun i => chkN (Nat.add (Nat.mul 2520 8) i)) 2520 = true := by decide +kernel
theorem tN9 : all (fun i => chkN (Nat.add (Nat.mul 2520 9) i)) 2520 = true := by decide +kernel
theorem tN10 : all (fun i => chkN (Nat.add (Nat.mul 2520 10) i)) 2520 = true := by decide +kernel
theorem tN11 : all (fun i => chkN (Nat.add (Nat.mul 2520 11) i)) 2520 = true := by decide +kernel
theorem tN12 : all (fun i => chkN (Nat.add (Nat.mul 2520 12) i)) 2520 = true := by decide +kernel
theorem tN13 : all (fun i => chkN (Nat.add (Nat.mul 2520 13) i)) 2520 = true := by decide +kernel
theorem tN14 : all (fun i => chkN (Nat.add (Nat.mul 2520 14) i)) 2520 = true := by decide +kernel
theorem tN15 : all (fun i => chkN (Nat.add (Nat.mul 2520 15) i)) 2520 = true := by decide +kernel
theorem tN : ∀ x < 40320, chkN x = true := part 2520 16 (by
  intro j hj
  interval_cases j
  · exact tN0
  · exact tN1
  · exact tN2
  · exact tN3
  · exact tN4
  · exact tN5
  · exact tN6
  · exact tN7
  · exact tN8
  · exact tN9
  · exact tN10
  · exact tN11
  · exact tN12
  · exact tN13
  · exact tN14
  · exact tN15
  )
end K8
