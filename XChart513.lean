import DefectDefs512
import Chart511
namespace XChart513
open DefectChart512
theorem X_range (D j : Nat) (hD : 12 ≤ D) (hj : j≤D) : X D j≤D := by
  unfold X
  split_ifs <;> omega

theorem Xmid (D j : Nat) (hD : 12≤D) (h₁ : 5≤j) (h₂ : j<D-6) :
    Chart511.Eidx D (X D j) = li D j := by
  have hX : X D j = if j%3=0 then j-1 else if j%3=1 then j-3 else j-2 := by
    simp [X,show j≠0 by omega,show j≠1 by omega,show j≠2 by omega,
      show j≠3 by omega,show j≠4 by omega,show j≠D-1 by omega,show j≠D by omega]
  have hl : li D j = j+3 := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hm := Nat.mod_lt j (by decide : 0<3)
  interval_cases h : j%3
  all_goals rw [hX,hl]; simp only [h,ite_true,ite_false,show (0:Nat)≠1 by decide,
      show (1:Nat)≠0 by decide,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide]
  all_goals rw [Chart511.interior (by omega) (by omega)]; split_ifs <;> omega

theorem edge0 (D : Nat) (hD : 12≤D) (hm : D%3=0) :
    Chart511.Eidx D (X D (0)) = li D (0) := by
  have hx : X D (0) = (D-2) := by simp (disch := omega) only [X,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Chart511.Eidx D (D-2) = (3) := by
    simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hl : li D (0) = (3) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [hx,he,hl]

theorem edge1 (D : Nat) (hD : 12≤D) (hm : D%3=0) :
    Chart511.Eidx D (X D (1)) = li D (1) := by
  have hx : X D (1) = (D-1) := by simp (disch := omega) only [X,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Chart511.Eidx D (D-1) = (4) := by
    simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hl : li D (1) = (4) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [hx,he,hl]

theorem edge2 (D : Nat) (hD : 12≤D) (hm : D%3=0) :
    Chart511.Eidx D (X D (2)) = li D (2) := by
  have hx : X D (2) = (1) := by simp (disch := omega) only [X,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Chart511.Eidx D (1) = (5) := by
    simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hl : li D (2) = (5) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [hx,he,hl]

theorem edge3 (D : Nat) (hD : 12≤D) (hm : D%3=0) :
    Chart511.Eidx D (X D (3)) = li D (3) := by
  have hx : X D (3) = (2) := by simp (disch := omega) only [X,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Chart511.Eidx D (2) = (6) := by
    simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hl : li D (3) = (6) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [hx,he,hl]

theorem edge4 (D : Nat) (hD : 12≤D) (hm : D%3=0) :
    Chart511.Eidx D (X D (4)) = li D (4) := by
  have hx : X D (4) = (0) := by simp (disch := omega) only [X,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Chart511.Eidx D (0) = (7) := by
    simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hl : li D (4) = (7) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [hx,he,hl]

theorem edge5 (D : Nat) (hD : 12≤D) (hm : D%3=0) :
    Chart511.Eidx D (X D (D-6)) = li D (D-6) := by
  have hx : X D (D-6) = (D-7) := by simp (disch := omega) only [X,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Chart511.Eidx D (D-7) = (D-3) := by
    simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hl : li D (D-6) = (D-3) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [hx,he,hl]

theorem edge6 (D : Nat) (hD : 12≤D) (hm : D%3=0) :
    Chart511.Eidx D (X D (D-5)) = li D (D-5) := by
  have hx : X D (D-5) = (D-8) := by simp (disch := omega) only [X,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Chart511.Eidx D (D-8) = (D-2) := by
    simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hl : li D (D-5) = (D-2) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [hx,he,hl]

theorem edge7 (D : Nat) (hD : 12≤D) (hm : D%3=0) :
    Chart511.Eidx D (X D (D-4)) = li D (D-4) := by
  have hx : X D (D-4) = (D-6) := by simp (disch := omega) only [X,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Chart511.Eidx D (D-6) = (D) := by
    simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hl : li D (D-4) = (D) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [hx,he,hl]

theorem edge8 (D : Nat) (hD : 12≤D) (hm : D%3=0) :
    Chart511.Eidx D (X D (D-3)) = li D (D-3) := by
  have hx : X D (D-3) = (D-4) := by simp (disch := omega) only [X,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Chart511.Eidx D (D-4) = (D-1) := by
    simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hl : li D (D-3) = (D-1) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [hx,he,hl]

theorem edge9 (D : Nat) (hD : 12≤D) (hm : D%3=0) :
    Chart511.Eidx D (X D (D-2)) = li D (D-2) := by
  have hx : X D (D-2) = (D-5) := by simp (disch := omega) only [X,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Chart511.Eidx D (D-5) = (1) := by
    simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hl : li D (D-2) = (1) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [hx,he,hl]

theorem edge10 (D : Nat) (hD : 12≤D) (hm : D%3=0) :
    Chart511.Eidx D (X D (D-1)) = li D (D-1) := by
  have hx : X D (D-1) = (D) := by simp (disch := omega) only [X,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Chart511.Eidx D (D) = (2) := by
    simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hl : li D (D-1) = (2) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [hx,he,hl]

theorem edge11 (D : Nat) (hD : 12≤D) (hm : D%3=0) :
    Chart511.Eidx D (X D (D)) = li D (D) := by
  have hx : X D (D) = (D-3) := by simp (disch := omega) only [X,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have he : Chart511.Eidx D (D-3) = (0) := by
    simp (disch := omega) only [Chart511.Eidx,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have hl : li D (D) = (0) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [hx,he,hl]

theorem Xchart (D j : Nat) (hD : 12≤D) (hm : D%3=0) (hj : j≤D) :
    Chart511.Eidx D (X D j) = li D j := by
  by_cases hh : 5≤j ∧ j<D-6
  · exact Xmid D j hD hh.1 hh.2
  · have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=D-6 ∨ j=D-5 ∨ j=D-4 ∨ j=D-3 ∨ j=D-2 ∨ j=D-1 ∨ j=D := by omega
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h
    · rw [h]; exact edge0 D hD hm
    · rw [h]; exact edge1 D hD hm
    · rw [h]; exact edge2 D hD hm
    · rw [h]; exact edge3 D hD hm
    · rw [h]; exact edge4 D hD hm
    · rw [h]; exact edge5 D hD hm
    · rw [h]; exact edge6 D hD hm
    · rw [h]; exact edge7 D hD hm
    · rw [h]; exact edge8 D hD hm
    · rw [h]; exact edge9 D hD hm
    · rw [h]; exact edge10 D hD hm
    · rw [h]; exact edge11 D hD hm
#print axioms Xchart
end XChart513
