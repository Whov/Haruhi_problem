import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

namespace OrderBound526
theorem lcm_le_pow (xs : Multiset ℕ) : xs.lcm≤2^xs.sum := by
  induction xs using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    rw [Multiset.lcm_cons,Multiset.sum_cons,pow_add]
    by_cases hx : x=0
    · simp [hx]
    by_cases hy : xs.lcm=0
    · simp [hy]
    exact (Nat.lcm_le_mul (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy)).trans
      (Nat.mul_le_mul Nat.lt_two_pow_self.le ih)

theorem fixes_zero {s : ℕ} (f : Equiv.Perm (Fin (s+1))) (h : f 0=0) :
    orderOf f≤2^s := by
  classical
  have hf : f.support ⊆ Finset.univ.erase 0 := by
    intro i hi
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    intro he
    subst i
    exact (Equiv.Perm.mem_support.mp hi) h
  have hh := Finset.card_le_card hf
  simp at hh
  rw [← Equiv.Perm.lcm_cycleType]
  exact (lcm_le_pow f.cycleType).trans (Nat.pow_le_pow_right (by decide)
    (by rw [Equiv.Perm.sum_cycleType]; omega))
#print axioms fixes_zero
end OrderBound526
