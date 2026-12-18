import OddCompare566
import OddFallbackCompare566
import UniformOdd545
import OddEntry566
namespace OddHead566
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
def Claim : Prop := ∀ h : ℕ, 4≤h →
  Almanac.LowerBoundAt (3*(2*h+1)+2) (OddEntry566.value (2*h+1))
theorem whole : Claim := by
  intro h hh w hw
  exact OddEntry566.conditional _ (by omega) (OddEntry566.core _ (by omega))
    (UniformOdd545.hit _ (by omega)) w hw
theorem exact (g : ℕ) (hg : 6≤g) :
    OddEntry566.value g = SuperpermLowerBounds.hpv (3*g+2)+OddExact566.value g := by
  have hp : PriceFamily544.period g=ActualPeriod511.period g := by
    unfold PriceFamily544.period; rw [if_neg (by omega)]
  have hr : PriceFamily544.period g-1=OddExact566.radius g := by rw [hp];rfl
  unfold OddEntry566.value OddGeneral566.bn OddGeneral566.cn OddGeneral566.qn OddPrice566.s OddPrice566.R
  unfold OddExact566.value OddExact566.correction OddExact566.cNat OddExact566.qNat OddExact566.tInt
  rw [hr]
  rfl

theorem at29 : OddEntry566.value 9=9157569217692329981973722960860 := by
  rw [exact 9 (by decide)]
  decide +kernel

theorem at35 : OddEntry566.value 11=10637080078244120559591349617509814462289 := by
  rw [exact 11 (by decide)]
  decide +kernel

theorem at41 : OddEntry566.value 13=34288866657085947075619363665699097629066159221631 := by
  rw [exact 13 (by decide)]
  decide +kernel
theorem gain29 : OddEntry566.value 9 = EntryFamily544.value 9+6181458393863 := by
  rw [at29,UniformOdd545.exact29]

theorem gain35 : OddEntry566.value 11 = EntryFamily544.value 11+389974173750196519125 := by
  rw [at35]
  decide +kernel

#print axioms gain29
#print axioms gain35
#print axioms at29
#print axioms at35
theorem stronger_than_both (h : ℕ) (hh : 4≤h) :
    max (EntryFamily544.value (2*h+1))
      (SuperpermLowerBounds.boundC (3*(2*h+1)+2) (General515.cn (2*h+1))
        (General515.bn (2*h+1)) (General515.qn (2*h+1))) < OddEntry566.value (2*h+1) :=
  max_lt_iff.mpr ⟨OddCompare566.strict _ (by omega), OddFallbackCompare566.strict _ (by omega)⟩
#print axioms stronger_than_both
#print axioms whole
end OddHead566
