import Entry539
import EntryFamily544
import ExactFamily545
namespace CompareFamily545
open SuperpermLowerBounds

theorem strict (g : ℕ) (hg : 8≤g) : Entry539.value g < EntryFamily544.value g := by
  have hp : Price539.period g = ActualPeriod511.period g := by
    unfold Price539.period; rw [if_neg (by omega)]
  have hr : Price539.period g-1 = ExactFamily545.radius g := by
    rw [hp]
    rfl
  have h₀ : Entry539.value g = hpv (3*g+2)+ExactFamily545.previous g := by
    unfold Entry539.value General539.bn General539.cn General539.qn Price539.s Price539.R
    unfold ExactFamily545.previous ExactFamily545.correction ExactFamily545.cNat ExactFamily545.qNat ExactFamily545.tInt
    rw [hr]
    rfl
  have hr2 : PriceFamily544.period g-1 = ExactFamily545.radius g := hr
  have h₁ : EntryFamily544.value g = hpv (3*g+2)+ExactFamily545.value g := by
    unfold EntryFamily544.value GeneralFamily544.bn GeneralFamily544.cn GeneralFamily544.qn PriceFamily544.s PriceFamily544.R
    unfold ExactFamily545.value ExactFamily545.correction ExactFamily545.cNat ExactFamily545.qNat ExactFamily545.tInt
    rw [hr2]
    rfl
  rw [h₀,h₁]
  exact Nat.add_lt_add_left (ExactFamily545.eventual g hg) _
#print axioms strict
end CompareFamily545
