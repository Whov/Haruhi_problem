import K8.Checks
/-! The checks of the tables, by the kernel. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace K8
theorem tF0 : all (fun i => chkF (Nat.add (Nat.mul 2520 0) i)) 2520 = true := by decide +kernel
theorem tF1 : all (fun i => chkF (Nat.add (Nat.mul 2520 1) i)) 2520 = true := by decide +kernel
theorem tF2 : all (fun i => chkF (Nat.add (Nat.mul 2520 2) i)) 2520 = true := by decide +kernel
theorem tF3 : all (fun i => chkF (Nat.add (Nat.mul 2520 3) i)) 2520 = true := by decide +kernel
theorem tF4 : all (fun i => chkF (Nat.add (Nat.mul 2520 4) i)) 2520 = true := by decide +kernel
theorem tF5 : all (fun i => chkF (Nat.add (Nat.mul 2520 5) i)) 2520 = true := by decide +kernel
theorem tF6 : all (fun i => chkF (Nat.add (Nat.mul 2520 6) i)) 2520 = true := by decide +kernel
theorem tF7 : all (fun i => chkF (Nat.add (Nat.mul 2520 7) i)) 2520 = true := by decide +kernel
theorem tF8 : all (fun i => chkF (Nat.add (Nat.mul 2520 8) i)) 2520 = true := by decide +kernel
theorem tF9 : all (fun i => chkF (Nat.add (Nat.mul 2520 9) i)) 2520 = true := by decide +kernel
theorem tF10 : all (fun i => chkF (Nat.add (Nat.mul 2520 10) i)) 2520 = true := by decide +kernel
theorem tF11 : all (fun i => chkF (Nat.add (Nat.mul 2520 11) i)) 2520 = true := by decide +kernel
theorem tF12 : all (fun i => chkF (Nat.add (Nat.mul 2520 12) i)) 2520 = true := by decide +kernel
theorem tF13 : all (fun i => chkF (Nat.add (Nat.mul 2520 13) i)) 2520 = true := by decide +kernel
theorem tF14 : all (fun i => chkF (Nat.add (Nat.mul 2520 14) i)) 2520 = true := by decide +kernel
theorem tF15 : all (fun i => chkF (Nat.add (Nat.mul 2520 15) i)) 2520 = true := by decide +kernel
theorem tF : ∀ x < 40320, chkF x = true := part 2520 16 (by
  intro j hj
  interval_cases j
  · exact tF0
  · exact tF1
  · exact tF2
  · exact tF3
  · exact tF4
  · exact tF5
  · exact tF6
  · exact tF7
  · exact tF8
  · exact tF9
  · exact tF10
  · exact tF11
  · exact tF12
  · exact tF13
  · exact tF14
  · exact tF15
  )
end K8
