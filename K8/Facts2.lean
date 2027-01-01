import K8.Checks
/-! The checks of the tables, by the kernel. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace K8
theorem tB0 : all (fun i => chkB (Nat.add (Nat.mul 2520 0) i)) 2520 = true := by decide +kernel
theorem tB1 : all (fun i => chkB (Nat.add (Nat.mul 2520 1) i)) 2520 = true := by decide +kernel
theorem tB2 : all (fun i => chkB (Nat.add (Nat.mul 2520 2) i)) 2520 = true := by decide +kernel
theorem tB3 : all (fun i => chkB (Nat.add (Nat.mul 2520 3) i)) 2520 = true := by decide +kernel
theorem tB4 : all (fun i => chkB (Nat.add (Nat.mul 2520 4) i)) 2520 = true := by decide +kernel
theorem tB5 : all (fun i => chkB (Nat.add (Nat.mul 2520 5) i)) 2520 = true := by decide +kernel
theorem tB6 : all (fun i => chkB (Nat.add (Nat.mul 2520 6) i)) 2520 = true := by decide +kernel
theorem tB7 : all (fun i => chkB (Nat.add (Nat.mul 2520 7) i)) 2520 = true := by decide +kernel
theorem tB8 : all (fun i => chkB (Nat.add (Nat.mul 2520 8) i)) 2520 = true := by decide +kernel
theorem tB9 : all (fun i => chkB (Nat.add (Nat.mul 2520 9) i)) 2520 = true := by decide +kernel
theorem tB10 : all (fun i => chkB (Nat.add (Nat.mul 2520 10) i)) 2520 = true := by decide +kernel
theorem tB11 : all (fun i => chkB (Nat.add (Nat.mul 2520 11) i)) 2520 = true := by decide +kernel
theorem tB12 : all (fun i => chkB (Nat.add (Nat.mul 2520 12) i)) 2520 = true := by decide +kernel
theorem tB13 : all (fun i => chkB (Nat.add (Nat.mul 2520 13) i)) 2520 = true := by decide +kernel
theorem tB14 : all (fun i => chkB (Nat.add (Nat.mul 2520 14) i)) 2520 = true := by decide +kernel
theorem tB15 : all (fun i => chkB (Nat.add (Nat.mul 2520 15) i)) 2520 = true := by decide +kernel
theorem tB : ∀ x < 40320, chkB x = true := part 2520 16 (by
  intro j hj
  interval_cases j
  · exact tB0
  · exact tB1
  · exact tB2
  · exact tB3
  · exact tB4
  · exact tB5
  · exact tB6
  · exact tB7
  · exact tB8
  · exact tB9
  · exact tB10
  · exact tB11
  · exact tB12
  · exact tB13
  · exact tB14
  · exact tB15
  )
theorem tO0 : all (fun i => chkO (Nat.add (Nat.mul 5040 0) i)) 5040 = true := by decide +kernel
theorem tO1 : all (fun i => chkO (Nat.add (Nat.mul 5040 1) i)) 5040 = true := by decide +kernel
theorem tO2 : all (fun i => chkO (Nat.add (Nat.mul 5040 2) i)) 5040 = true := by decide +kernel
theorem tO3 : all (fun i => chkO (Nat.add (Nat.mul 5040 3) i)) 5040 = true := by decide +kernel
theorem tO4 : all (fun i => chkO (Nat.add (Nat.mul 5040 4) i)) 5040 = true := by decide +kernel
theorem tO5 : all (fun i => chkO (Nat.add (Nat.mul 5040 5) i)) 5040 = true := by decide +kernel
theorem tO6 : all (fun i => chkO (Nat.add (Nat.mul 5040 6) i)) 5040 = true := by decide +kernel
theorem tO7 : all (fun i => chkO (Nat.add (Nat.mul 5040 7) i)) 5040 = true := by decide +kernel
theorem tO : ∀ x < 40320, chkO x = true := part 5040 8 (by
  intro j hj
  interval_cases j
  · exact tO0
  · exact tO1
  · exact tO2
  · exact tO3
  · exact tO4
  · exact tO5
  · exact tO6
  · exact tO7
  )
theorem tI0 : all (fun i => chkI (Nat.add (Nat.mul 960 0) i)) 960 = true := by decide +kernel
theorem tI1 : all (fun i => chkI (Nat.add (Nat.mul 960 1) i)) 960 = true := by decide +kernel
theorem tI2 : all (fun i => chkI (Nat.add (Nat.mul 960 2) i)) 960 = true := by decide +kernel
theorem tI3 : all (fun i => chkI (Nat.add (Nat.mul 960 3) i)) 960 = true := by decide +kernel
theorem tI4 : all (fun i => chkI (Nat.add (Nat.mul 960 4) i)) 960 = true := by decide +kernel
theorem tI5 : all (fun i => chkI (Nat.add (Nat.mul 960 5) i)) 960 = true := by decide +kernel
theorem tI : ∀ x < 5760, chkI x = true := part 960 6 (by
  intro j hj
  interval_cases j
  · exact tI0
  · exact tI1
  · exact tI2
  · exact tI3
  · exact tI4
  · exact tI5
  )
end K8
