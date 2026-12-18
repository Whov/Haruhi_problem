import General515
import Entry565
import Fallback565
namespace FallbackCompare565
open SuperpermLowerBounds

theorem strict (g : ℕ) (hg : 6≤g) :
    boundC (3*g+2) (General515.cn g) (General515.bn g) (General515.qn g) < Entry565.value g := by
  have hp : Price534.period g=ActualPeriod511.period g := by unfold Price534.period; rw [if_neg (by omega)]
  have hr : Price534.period g-1=Fallback565.radius g := by rw [hp]; rfl
  have h₀ : boundC (3*g+2) (General515.cn g) (General515.bn g) (General515.qn g) =
      hpv (3*g+2)+Fallback565.previous g := by
    unfold General515.bn General515.cn General515.qn Price515.s Price515.R
    unfold Fallback565.previous Fallback565.correction Fallback565.cNat Fallback565.qNat Fallback565.tInt
    change _ = _
    rw [←hp,hr]
    rfl
  have h₁ : Entry565.value g=hpv (3*g+2)+Fallback565.value g := by
    unfold Entry565.value General565.bn General565.cn General565.qn Price565.s Price565.R
    unfold Fallback565.value Fallback565.correction Fallback565.cNat Fallback565.qNat Fallback565.tInt
    rw [hr]
    rfl
  rw [h₀,h₁]
  exact Nat.add_lt_add_left (Fallback565.all g hg) _
#print axioms strict
end FallbackCompare565
