import Entry535
import Entry543
import Exact543
namespace Compare543
open SuperpermLowerBounds

theorem strict (g : ℕ) (hg : 6≤g) : Entry535.value g < Entry543.value g := by
  have hp : Price534.period g = ActualPeriod511.period g := by
    unfold Price534.period; rw [if_neg (by omega)]
  have hr : Price534.period g-1 = Exact543.radius g := by
    rw [hp]
    rfl
  have h₀ : Entry535.value g = hpv (3*g+2)+Exact543.previous g := by
    unfold Entry535.value General535.bn General535.cn General535.qn Price535.s Price535.R
    unfold Exact543.previous Exact543.correction Exact543.cNat Exact543.qNat Exact543.tInt
    rw [hr]
    rfl
  have h₁ : Entry543.value g = hpv (3*g+2)+Exact543.value g := by
    unfold Entry543.value General543.bn General543.cn General543.qn Price543.s Price543.R
    unfold Exact543.value Exact543.correction Exact543.cNat Exact543.qNat Exact543.tInt
    rw [hr]
    rfl
  rw [h₀,h₁]
  exact Nat.add_lt_add_left (Exact543.all g hg) _
#print axioms strict
end Compare543
