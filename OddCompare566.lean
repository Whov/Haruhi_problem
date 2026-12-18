import EntryFamily544
import OddEntry566
import OddExact566
namespace OddCompare566
open SuperpermLowerBounds

theorem strict (g : ℕ) (hg : 6≤g) : EntryFamily544.value g < OddEntry566.value g := by
  have hp : PriceFamily544.period g = ActualPeriod511.period g := by
    unfold PriceFamily544.period; rw [if_neg (by omega)]
  have hr : PriceFamily544.period g-1 = OddExact566.radius g := by
    rw [hp]
    rfl
  have h₀ : EntryFamily544.value g = hpv (3*g+2)+OddExact566.previous g := by
    unfold EntryFamily544.value GeneralFamily544.bn GeneralFamily544.cn GeneralFamily544.qn PriceFamily544.s PriceFamily544.R
    unfold OddExact566.previous OddExact566.correction OddExact566.cNat OddExact566.qNat OddExact566.tInt
    rw [hr]
    rfl
  have h₁ : OddEntry566.value g = hpv (3*g+2)+OddExact566.value g := by
    unfold OddEntry566.value OddGeneral566.bn OddGeneral566.cn OddGeneral566.qn OddPrice566.s OddPrice566.R
    unfold OddExact566.value OddExact566.correction OddExact566.cNat OddExact566.qNat OddExact566.tInt
    rw [hr]
    rfl
  rw [h₀,h₁]
  exact Nat.add_lt_add_left (OddExact566.all g hg) _
#print axioms strict
end OddCompare566
