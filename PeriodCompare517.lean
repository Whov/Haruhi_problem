import Mathlib.Tactic

namespace PeriodCompare517
def shape (k i : ℕ) :=
  match i with
  | 0 => 18*k+19
  | 1 => (14*k+17).lcm (4*k+5)
  | 2 => 18*k+25
  | 3 => (11*k+17).lcm (7*k+11)
  | 4 => (7*k+12).lcm (4*k+7)
  | _ => (7*k+13).lcm (11*k+21)

theorem lcm_le_sq (a b N : ℕ) (ha : 0<a) (hb : 0<b)
    (ha' : a≤N) (hb' : b≤N) : a.lcm b ≤ N^2 := by
  rw [pow_two]
  exact le_trans (Nat.lcm_le_mul ha hb) (Nat.mul_le_mul ha' hb')

theorem period_upper (k i : ℕ) (hi : i<6) :
    shape k i ≤ (18*k+20+3*i)^2 := by
  interval_cases i
  all_goals simp only [shape]
  all_goals try (apply lcm_le_sq <;> omega)
  all_goals
    apply le_trans _ (show 18*k+20+3*_ ≤ (18*k+20+3*_)^2 by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
    omega

#print axioms period_upper
end PeriodCompare517
