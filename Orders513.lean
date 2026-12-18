import CycleSteps512
import Period448
open Function
namespace Orders513
open DefectChart512 CycleSteps512

def small (g k : Nat) := if k=0 then 0 else 3*g+1-3*k
def big (g k : Nat) := if k=0 then 1 else if k=1 then 3*g-1 else if k=2 then 3*g
  else if k%2=1 then 3*(g-(k-1)/2) else 3*(g-(k-2)/2)-1

theorem small_pos (g k : Nat) (hk : k≥1) : small g k=3*g+1-3*k := by
  simp [small,show k≠0 by omega]

theorem bigOdd (g k : Nat) (hk : 3≤k) (hm : k%2=1) :
    big g k=3*(g-(k-1)/2) := by
  simp [big,show k≠0 by omega,show k≠1 by omega,show k≠2 by omega,hm]

theorem bigEven (g k : Nat) (hk : 3≤k) (hm : k%2=0) :
    big g k=3*(g-(k-2)/2)-1 := by
  simp [big,show k≠0 by omega,show k≠1 by omega,show k≠2 by omega,hm]

theorem small_step (g k : Nat) (hg : 4≤g) (hk : k<g) :
    X (3*g) (small g k)=small g ((k+1)%g) := by
  by_cases hz : k=0
  · subst k
    rw [show small g 0=0 by rfl,X_zero g hg,Nat.mod_eq_of_lt (by omega),small_pos g 1 (by omega)]
    omega
  by_cases he : k+1=g
  · rw [he,Nat.mod_self,show small g 0=0 by rfl,small_pos _ _ (by omega),
      show k=g-1 by omega,X_small_last g hg]
  · rw [Nat.mod_eq_of_lt (by omega),small_pos _ _ (by omega),
      small_pos _ _ (by omega),X_small g k hg (by omega) (by omega)]

theorem big_step (g k : Nat) (hg : 4≤g) (hk : k<2*g+1) :
    X (3*g) (big g k)=big g ((k+1)%(2*g+1)) := by
  have he := X_large_edges g hg
  by_cases ht : k=2*g
  · have hb : big g k=2 := by rw [bigEven g k (by omega) (by omega)]; omega
    rw [hb,show k+1=2*g+1 by omega,Nat.mod_self,he.2.2.2]
    rfl
  rw [Nat.mod_eq_of_lt (by omega)]
  by_cases hs : k≤2
  · have hc : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases hc with h|h|h
    · rw [h]; exact he.1
    · rw [h]; exact he.2.1
    · rw [h,show big g 2=3*g by simp [big],bigOdd g 3 (by omega) (by omega)]
      exact he.2.2.1
  · by_cases hm : k%2=1
    · rw [bigOdd g k (by omega) hm,bigEven g (k+1) (by omega) (by omega)]
      rw [X_pair_first g _ hg (by omega) (by omega)]
      omega
    · rw [bigEven g k (by omega) (by omega),bigOdd g (k+1) (by omega) (by omega)]
      rw [X_pair_second g _ hg (by omega) (by omega)]
      omega

theorem x_cover (g j : Nat) (hg : 4≤g) (hj : j≤3*g) :
    (∃ k<g, small g k=j) ∨ (∃ k<2*g+1, big g k=j) := by
  by_cases h : j=0 ∨ j=1 ∨ j=3*g-1 ∨ j=3*g
  · rcases h with hz|h1|h2|h3
    · exact Or.inl ⟨0,by omega,by simp [small,hz]⟩
    · exact Or.inr ⟨0,by omega,by simp [big,h1]⟩
    · exact Or.inr ⟨1,by omega,by simp [big,h2]⟩
    · exact Or.inr ⟨2,by omega,by simp [big,h3]⟩
  by_cases hm : j%3=1
  · refine Or.inl ⟨g-(j-1)/3, by omega, ?_⟩
    rw [small_pos _ _ (by omega)]
    omega
  by_cases h0 : j%3=0
  · refine Or.inr ⟨2*(g-j/3)+1, by omega, ?_⟩
    rw [bigOdd _ _ (by omega) (by omega)]
    omega
  · refine Or.inr ⟨2*(g-(j+1)/3)+2, by omega, ?_⟩
    rw [bigEven _ _ (by omega) (by omega)]
    omega

theorem X_order (g j : Nat) (hg : 4≤g) (hj : j≤3*g) :
    ((X (3*g))^[g*(2*g+1)]) j=j := by
  rcases x_cover g j hg hj with ⟨k,hk,he⟩|⟨k,hk,he⟩
  · rw [←he,Period448.phase (by omega) (small_step g · hg) _ _ hk]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]
  · rw [←he,Period448.phase (by omega) (big_step g · hg) _ _ hk]
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hk]

#print axioms X_order
end Orders513
