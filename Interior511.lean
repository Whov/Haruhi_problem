import Phase511
namespace Interior511
open Phase511 Short511 Period448

theorem middle (g j : Nat) (hg : 4≤g) (hj : 4≤j) (hu : j < 3*g-6) :
    advanceIndex g (si (3*g) j) =
      if j%3=0 then j+3 else if j%3=1 then j+4 else j+2 := by
  have hs : si (3*g) j = j-4 := by
    unfold si
    split_ifs <;> omega
  rw [hs]
  have hm := Nat.mod_lt j (by decide : 0<3)
  interval_cases hmod : j%3
  · have ht : (j-4)%3=2 := by omega
    unfold advanceIndex codeA modOne a
    simp [hmod,ht,show j-4 ≠ 0 by omega,show j-4 ≠ 3*g by omega,show j-4 ≠ 3*g-1 by omega]
    split_ifs <;> omega
  · have ht : (j-4)%3=0 := by omega
    unfold advanceIndex codeA modOne a
    simp [hmod,ht,show j-4 ≠ 3*g by omega,show j-4 ≠ 3*g-1 by omega]
    split_ifs <;> omega
  · have ht : (j-4)%3=1 := by omega
    unfold advanceIndex codeB modOne b
    simp [hmod,ht]
    split_ifs <;> omega

#print axioms middle
end Interior511
