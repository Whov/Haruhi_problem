import General515
import OddEntry566
import OddFallback566
namespace OddFallbackCompare566
open SuperpermLowerBounds

theorem strict (g : ℕ) (hg : 6≤g) :
    boundC (3*g+2) (General515.cn g) (General515.bn g) (General515.qn g) < OddEntry566.value g := by
  have hp : PriceFamily544.period g=ActualPeriod511.period g := by unfold PriceFamily544.period; rw [if_neg (by omega)]
  have hr : PriceFamily544.period g-1=OddFallback566.radius g := by rw [hp]; rfl
  have h₀ : boundC (3*g+2) (General515.cn g) (General515.bn g) (General515.qn g) =
      hpv (3*g+2)+OddFallback566.previous g := by
    unfold General515.bn General515.cn General515.qn Price515.s Price515.R
    unfold OddFallback566.previous OddFallback566.correction OddFallback566.cNat OddFallback566.qNat OddFallback566.tInt
    change _ = _
    rw [←hp,hr]
    rfl
  have h₁ : OddEntry566.value g=hpv (3*g+2)+OddFallback566.value g := by
    unfold OddEntry566.value OddGeneral566.bn OddGeneral566.cn OddGeneral566.qn OddPrice566.s OddPrice566.R
    unfold OddFallback566.value OddFallback566.correction OddFallback566.cNat OddFallback566.qNat OddFallback566.tInt
    rw [hr]
    rfl
  rw [h₀,h₁]
  exact Nat.add_lt_add_left (OddFallback566.all g hg) _
#print axioms strict
end OddFallbackCompare566
