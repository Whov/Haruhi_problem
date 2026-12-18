import Uniform565
import FallbackCompare565

namespace EvenHead565
def Claim : Prop :=
  ∀ (h : ℕ), 3≤h → Almanac.LowerBoundAt (3*(2*h)+2) (Entry565.value (2*h))

theorem whole : Claim := Uniform565.checked

theorem exact (g : ℕ) (hg : 6≤g) :
    Entry565.value g = SuperpermLowerBounds.hpv (3*g+2)+Exact565.value g := by
  have hp : Price534.period g=ActualPeriod511.period g := by
    unfold Price534.period; rw [if_neg (by omega)]
  have hr : Price534.period g-1=Exact565.radius g := by rw [hp];rfl
  unfold Entry565.value General565.bn General565.cn General565.qn Price565.s Price565.R
  unfold Exact565.value Exact565.correction Exact565.cNat Exact565.qNat Exact565.tInt
  rw [hr]
  rfl

theorem at26 : Entry565.value 8=419425286517633934159053269 := by
  rw [exact 8 (by decide)]
  decide +kernel

theorem at32 : Entry565.value 10=271619520057477321729387830563512113 := by
  rw [exact 10 (by decide)]
  decide +kernel

theorem stronger_than_both (h : ℕ) (hh : 3≤h) :
    max (Entry543.value (2*h))
      (SuperpermLowerBounds.boundC (3*(2*h)+2) (General515.cn (2*h))
        (General515.bn (2*h)) (General515.qn (2*h))) < Entry565.value (2*h) := by
  exact max_lt_iff.mpr ⟨Uniform565.strictly_better h hh, FallbackCompare565.strict _ (by omega)⟩

#print axioms whole
#print axioms at26
#print axioms at32
#print axioms stronger_than_both
end EvenHead565
