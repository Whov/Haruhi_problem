import DefectDefs512
namespace CycleSteps512
open DefectChart512

theorem X_zero (g : Nat) (hg : 4≤g) : X (3*g) 0=3*g-2 := by simp [X]

theorem X_small (g k : Nat) (hg : 4≤g) (hk : 1≤k) (hkg : k+1<g) :
    X (3*g) (3*g+1-3*k) = 3*g+1-3*(k+1) := by
  unfold X
  split_ifs <;> omega

theorem X_small_last (g : Nat) (hg : 4≤g) :
    X (3*g) (3*g+1-3*(g-1)) = 0 := by
  rw [show 3*g+1-3*(g-1)=4 by omega]
  simp [X]

theorem X_pair_first (g c : Nat) (hg : 4≤g) (hc : 1≤c) (hcg : c<g) :
    X (3*g) (3*c) = 3*c-1 := by
  unfold X
  split_ifs <;> omega

theorem X_pair_second (g c : Nat) (hg : 4≤g) (hc : 2≤c) (hcg : c<g) :
    X (3*g) (3*c-1) = 3*(c-1) := by
  unfold X
  split_ifs <;> omega

theorem X_large_edges (g : Nat) (hg : 4≤g) :
    X (3*g) 1=3*g-1 ∧ X (3*g) (3*g-1)=3*g ∧ X (3*g) (3*g)=3*(g-1) ∧
    X (3*g) 2=1 := by
  refine ⟨by simp [X],?_,?_,by simp [X]⟩
  all_goals unfold X; split_ifs <;> omega

theorem Y_glue_split (g : Nat) (hg : 4≤g) :
    Y (3*g) 0=3*g-1 ∧ Y (3*g) 1=3*g-2 ∧ Y (3*g) 2=2 ∧ Y (3*g) 3=1 := by
  simp [Y,swap4,X]

theorem Y_other (D j : Nat) (hj : 4≤j) : Y D j=X D j := by
  unfold Y swap4
  split_ifs <;> omega

#print axioms X_small
#print axioms X_pair_first
#print axioms X_pair_second
#print axioms Y_glue_split
end CycleSteps512
