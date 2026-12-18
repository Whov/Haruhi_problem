import Entry543
import Entry565
import Exact565
namespace Compare565
open SuperpermLowerBounds

theorem strict (g : ℕ) (hg : 6≤g) : Entry543.value g < Entry565.value g := by
  have hp : Price534.period g = ActualPeriod511.period g := by
    unfold Price534.period; rw [if_neg (by omega)]
  have hr : Price534.period g-1 = Exact565.radius g := by
    rw [hp]
    rfl
  have h₀ : Entry543.value g = hpv (3*g+2)+Exact565.previous g := by
    unfold Entry543.value General543.bn General543.cn General543.qn Price543.s Price543.R
    unfold Exact565.previous Exact565.correction Exact565.cNat Exact565.qNat Exact565.tInt
    rw [hr]
    rfl
  have h₁ : Entry565.value g = hpv (3*g+2)+Exact565.value g := by
    unfold Entry565.value General565.bn General565.cn General565.qn Price565.s Price565.R
    unfold Exact565.value Exact565.correction Exact565.cNat Exact565.qNat Exact565.tInt
    rw [hr]
    rfl
  rw [h₀,h₁]
  exact Nat.add_lt_add_left (Exact565.all g hg) _
#print axioms strict
end Compare565
