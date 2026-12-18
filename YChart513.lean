import Short511
import XChart513
namespace YChart513
open DefectChart512 Short511 XChart513
def A (D j : Nat) := if j=0 then 3 else if j=1 then 2 else
  if j=D-3 then D else if j=D-2 then D-1 else if j=D-1 then 0
  else if j=D then 1 else j+2

theorem Amiddle (D j : Nat) (hD : 12≤D) (h₁ : 2≤j) (h₂ : j≤D-4) : A D j=j+2 := by
  unfold A; split_ifs <;> omega

theorem limiddle (D j : Nat) (hD : 12≤D) (h₂ : j≤D-5) : li D j=j+3 := by
  unfold li; split_ifs <;> omega

theorem Amid (D j : Nat) (hD : 12≤D) (h₁ : 4≤j) (h₂ : j≤D-4) :
    li D (li D (si D j)) = A D j := by
  have hh : si D j = j-4 := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [hh]
  conv_lhs => arg 2; rw [limiddle D _ hD (by omega)]
  rw [limiddle D _ hD (by omega),Amiddle D j hD (by omega) h₂]
  omega
theorem aedge0 (D : Nat) (hD : 12≤D) : li D (li D (si D (0))) = A D (0) := by
  have h0 : si D (0) = (D) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : li D (D) = (0) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : li D (0) = (3) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : A D (0) = (3) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3]

theorem aedge1 (D : Nat) (hD : 12≤D) : li D (li D (si D (1))) = A D (1) := by
  have h0 : si D (1) = (D-3) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : li D (D-3) = (D-1) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : li D (D-1) = (2) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : A D (1) = (2) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3]

theorem aedge2 (D : Nat) (hD : 12≤D) : li D (li D (si D (2))) = A D (2) := by
  have h0 : si D (2) = (D-2) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : li D (D-2) = (1) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : li D (1) = (4) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : A D (2) = (4) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3]

theorem aedge3 (D : Nat) (hD : 12≤D) : li D (li D (si D (3))) = A D (3) := by
  have h0 : si D (3) = (D-1) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : li D (D-1) = (2) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : li D (2) = (5) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : A D (3) = (5) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3]

theorem aedge4 (D : Nat) (hD : 12≤D) : li D (li D (si D (D-3))) = A D (D-3) := by
  have h0 : si D (D-3) = (D-7) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : li D (D-7) = (D-4) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : li D (D-4) = (D) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : A D (D-3) = (D) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3]

theorem aedge5 (D : Nat) (hD : 12≤D) : li D (li D (si D (D-2))) = A D (D-2) := by
  have h0 : si D (D-2) = (D-6) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : li D (D-6) = (D-3) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : li D (D-3) = (D-1) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : A D (D-2) = (D-1) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3]

theorem aedge6 (D : Nat) (hD : 12≤D) : li D (li D (si D (D-1))) = A D (D-1) := by
  have h0 : si D (D-1) = (D-4) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : li D (D-4) = (D) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : li D (D) = (0) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : A D (D-1) = (0) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3]

theorem aedge7 (D : Nat) (hD : 12≤D) : li D (li D (si D (D))) = A D (D) := by
  have h0 : si D (D) = (D-5) := by simp (disch := omega) only [si,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : li D (D-5) = (D-2) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : li D (D-2) = (1) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : A D (D) = (1) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3]

theorem Achart (D j : Nat) (hD : 12≤D) (hj : j≤D) : li D (li D (si D j)) = A D j := by
  by_cases hm : 4≤j ∧ j≤D-4
  · exact Amid D j hD hm.1 hm.2
  · have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=D-3 ∨ j=D-2 ∨ j=D-1 ∨ j=D := by omega
    rcases h with h|h|h|h|h|h|h|h
    · rw [h]; exact aedge0 D hD
    · rw [h]; exact aedge1 D hD
    · rw [h]; exact aedge2 D hD
    · rw [h]; exact aedge3 D hD
    · rw [h]; exact aedge4 D hD
    · rw [h]; exact aedge5 D hD
    · rw [h]; exact aedge6 D hD
    · rw [h]; exact aedge7 D hD

theorem cedge0 (D : Nat) (hD : 12≤D) : A D (li D (0)) = li D (swap4 (A D (0))) := by
  have h0 : li D (0) = (3) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : A D (3) = (5) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : A D (0) = (3) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : swap4 (3) = (2) := by simp (disch := omega) only [swap4,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h4 : li D (2) = (5) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3,h4]

theorem cedge1 (D : Nat) (hD : 12≤D) : A D (li D (1)) = li D (swap4 (A D (1))) := by
  have h0 : li D (1) = (4) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : A D (4) = (6) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : A D (1) = (2) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : swap4 (2) = (3) := by simp (disch := omega) only [swap4,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h4 : li D (3) = (6) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3,h4]

theorem cedge2 (D : Nat) (hD : 12≤D) : A D (li D (D-6)) = li D (swap4 (A D (D-6))) := by
  have h0 : li D (D-6) = (D-3) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : A D (D-3) = (D) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : A D (D-6) = (D-4) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : swap4 (D-4) = (D-4) := by simp (disch := omega) only [swap4,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h4 : li D (D-4) = (D) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3,h4]

theorem cedge3 (D : Nat) (hD : 12≤D) : A D (li D (D-5)) = li D (swap4 (A D (D-5))) := by
  have h0 : li D (D-5) = (D-2) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : A D (D-2) = (D-1) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : A D (D-5) = (D-3) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : swap4 (D-3) = (D-3) := by simp (disch := omega) only [swap4,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h4 : li D (D-3) = (D-1) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3,h4]

theorem cedge4 (D : Nat) (hD : 12≤D) : A D (li D (D-4)) = li D (swap4 (A D (D-4))) := by
  have h0 : li D (D-4) = (D) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : A D (D) = (1) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : A D (D-4) = (D-2) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : swap4 (D-2) = (D-2) := by simp (disch := omega) only [swap4,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h4 : li D (D-2) = (1) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3,h4]

theorem cedge5 (D : Nat) (hD : 12≤D) : A D (li D (D-3)) = li D (swap4 (A D (D-3))) := by
  have h0 : li D (D-3) = (D-1) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : A D (D-1) = (0) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : A D (D-3) = (D) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : swap4 (D) = (D) := by simp (disch := omega) only [swap4,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h4 : li D (D) = (0) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3,h4]

theorem cedge6 (D : Nat) (hD : 12≤D) : A D (li D (D-2)) = li D (swap4 (A D (D-2))) := by
  have h0 : li D (D-2) = (1) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : A D (1) = (2) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : A D (D-2) = (D-1) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : swap4 (D-1) = (D-1) := by simp (disch := omega) only [swap4,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h4 : li D (D-1) = (2) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3,h4]

theorem cedge7 (D : Nat) (hD : 12≤D) : A D (li D (D-1)) = li D (swap4 (A D (D-1))) := by
  have h0 : li D (D-1) = (2) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : A D (2) = (4) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : A D (D-1) = (0) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : swap4 (0) = (1) := by simp (disch := omega) only [swap4,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h4 : li D (1) = (4) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3,h4]

theorem cedge8 (D : Nat) (hD : 12≤D) : A D (li D (D)) = li D (swap4 (A D (D))) := by
  have h0 : li D (D) = (0) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h1 : A D (0) = (3) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h2 : A D (D) = (1) := by simp (disch := omega) only [A,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h3 : swap4 (1) = (0) := by simp (disch := omega) only [swap4,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  have h4 : li D (0) = (3) := by simp (disch := omega) only [li,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
  rw [h0,h1,h2,h3,h4]

theorem comm (D j : Nat) (hD : 12≤D) (hj : j≤D) : A D (li D j) = li D (swap4 (A D j)) := by
  by_cases hm : 2≤j ∧ j≤D-7
  · rw [limiddle D j hD (by omega),Amiddle D (j+3) hD (by omega) (by omega),
       Amiddle D j hD hm.1 (by omega)]
    have ht : swap4 (j+2)=j+2 := by simp (disch := omega) only [swap4,ite_eq_left,ite_eq_right,ite_true,ite_false] <;> omega
    rw [ht,limiddle D (j+2) hD (by omega)]
  · have h : j=0 ∨ j=1 ∨ j=D-6 ∨ j=D-5 ∨ j=D-4 ∨ j=D-3 ∨ j=D-2 ∨ j=D-1 ∨ j=D := by omega
    rcases h with h|h|h|h|h|h|h|h|h
    · rw [h]; exact cedge0 D hD
    · rw [h]; exact cedge1 D hD
    · rw [h]; exact cedge2 D hD
    · rw [h]; exact cedge3 D hD
    · rw [h]; exact cedge4 D hD
    · rw [h]; exact cedge5 D hD
    · rw [h]; exact cedge6 D hD
    · rw [h]; exact cedge7 D hD
    · rw [h]; exact cedge8 D hD

theorem Ychart (D j : Nat) (hD : 12≤D) (hm : D%3=0) (hj : j≤D) :
    Chart511.Eidx D (Y D (A D j)) = A D (li D j) := by
  have ha : A D j≤D := by unfold A; split_ifs <;> omega
  have ht : swap4 (A D j)≤D := by unfold swap4; split_ifs <;> omega
  unfold Y
  rw [Xchart D _ hD hm ht, comm D j hD hj]

#print axioms Achart
#print axioms Ychart
end YChart513
