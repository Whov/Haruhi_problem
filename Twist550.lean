import Twist549
namespace Twist550
open Twist549
theorem period_of_multiple (m L i : ℕ) (hm : 4 ≤ m) (hi : i ≤ 3*m) (hL : 3*m ∣ 9*L) :
    run (twist (3*m)) (2*L) i=i := by
  let n := 3*m
  have hn : 12 ≤ n := by dsimp [n]; omega
  by_cases h0 : i=0
  · subst i
    have H (k : ℕ) : run (twist n) k 0=0 := by
      induction k with
      | zero => rfl
      | succ k ih => simp [run,ih,twist]
    exact H _
  have lift (j : ℕ) (hj : 1 ≤ j ∧ j ≤ n) :
      proj (run (twist n) L j) = proj j := by
    have h := run_fold hn (by simp [n]) hj L
    obtain ⟨k,hk⟩ := hL
    rw [show 9*L=n*k from hk,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show proj j-1<n by unfold proj; split_ifs <;> omega)] at h
    have hv := (run_range hn hj L).1
    have hp : 1 ≤ proj j := by unfold proj; split_ifs <;> omega
    have hq : 1 ≤ proj (run (twist n) L j) := by unfold proj; split_ifs <;> omega
    omega
  have hp : 1 ≤ i ∧ i ≤ n := by dsimp [n]; omega
  let j := run (twist n) L i
  have hj : 1 ≤ j ∧ j ≤ n := run_range hn hp L
  have he : proj i = proj j := (lift i hp).symm
  have he' : proj i = proj (run (twist n) L j) := he.trans (lift j hj).symm
  change run (twist n) (2*L) i=i
  rw [show 2*L=L+L by omega,run_add]
  by_cases hji : j=i
  · change run (twist n) L j=i
    rwa [hji]
  by_contra hbad
  have e := proj_fiber hji hbad he he'
  exact hji (run_inj hn hj hp L e.symm)


#print axioms period_of_multiple
end Twist550
