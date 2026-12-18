import Group536
import Entry535
import PathTable531

namespace Uniform536
def Lower : Prop :=
  ∀ h : ℕ, 3≤h → ∀ w : Almanac.Word (3*(2*h)+2),
    Almanac.IsSuperpermutation (3*(2*h)+2) w → Entry535.value (2*h) ≤ w.length

theorem even_hit_of (h : ℕ) (hh : 3≤h) (ha : Chart535.ScalarGoal (2*h)) : Fast535.Hit (2*h) (Price534.period (2*h)) := by
  have h6 : 6≤2*h := by omega
  have hp : Price534.period (2*h)=ActualPeriod511.period (2*h) := by
    unfold Price534.period
    rw [if_neg (by omega)]
  apply Chart535.bridge (2*h) (Price534.period (2*h)) (by omega)
    (by have := Price534.period_lower (2*h) (by omega); omega) ha
  rw [hp]
  exact ActualPeriod511.actual _ _ (by simp) h6

theorem checked_of (ha : ∀ h : ℕ, 3≤h → Chart535.ScalarGoal (2*h)) : Lower := by
  intro h hh w hw
  have hx := even_hit_of h hh (ha h hh)
  have hs : LiteralY531.ScalarHit (2*h) := by
    intro i hi
    exact FourY531.core _ _ (by omega) (by omega) hi
  exact Entry535.conditional (2*h) (by omega) hs hx w hw

#print axioms checked_of
end Uniform536
