import CoordFamily539
import ScalarFamily538
import FamilyArith538
import EntryFamily544
import CompareFamily545
namespace UniformOdd545
theorem hit (g : ℕ) (hg : 6≤g) : Family538.Hit g (PriceFamily544.period g) := by
  have hs : ScalarFamily538.Goal g := CoordFamily539.transfer g (by omega) (fun i hi => FamilyArith538.main g i (by omega) hi)
  apply ScalarFamily538.transfer g _ (by omega)
    (by have := PriceFamily544.period_lower g (by omega); omega) hs
  rw [show PriceFamily544.period g = ActualPeriod511.period g by
    unfold PriceFamily544.period; rw [if_neg (by omega)]]
  exact ActualPeriod511.actual _ _ (by simp) hg

theorem checked (h : Nat) (hh : 4≤h) (w : Almanac.Word (3*(2*h+1)+2))
    (hw : Almanac.IsSuperpermutation (3*(2*h+1)+2) w) :
    EntryFamily544.value (2*h+1) ≤ w.length :=
  EntryFamily544.conditional _ (by omega) (EntryFamily544.core _ (by omega))
    (hit _ (by omega)) w hw
theorem strict (h : Nat) (hh : 4≤h) :
    Entry539.value (2*h+1) < EntryFamily544.value (2*h+1) := CompareFamily545.strict _ (by omega)
theorem exact29 : EntryFamily544.value 9 = 9157569217692329975792264566997 := by decide +kernel
#print axioms checked
#print axioms strict
#print axioms exact29
end UniformOdd545
