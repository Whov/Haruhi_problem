import AlmanacDefs
import LowerBounds.TropicS13

/-! The Almanac template for the thirteen-symbol bound. -/

namespace LowerLinks

/-- Pantone's `Covers` is the Almanac's `IsSuperpermutation` (as in Djokovic's `LowerLinks.lean`). -/
theorem covers_iff_isSuperpermutation {n : Nat} (w : List (Fin n)) :
    SuperpermutationBounds.Covers w ↔ Almanac.IsSuperpermutation n w := by
  constructor
  · intro h p hnd hlen
    obtain ⟨u, v, huv⟩ := h p hlen hnd
    show ∃ s t, s ++ p ++ t = w
    exact ⟨u, v, huv.symm⟩
  · intro h p hlen hnd
    obtain ⟨u, v, huv⟩ : ∃ s t, s ++ p ++ t = w := h p hnd hlen
    exact ⟨u, v, huv.symm⟩

/-- Every superpermutation on 13 symbols has at least 6,746,627,286 letters. -/
theorem lower_thirteen : Almanac.LowerBoundAt 13 6746627286 := fun w hw =>
  SuperpermLowerBounds.Tropic.TropicS13.covers_length_ge_6746627286 w
    ((covers_iff_isSuperpermutation w).mpr hw)

end LowerLinks

#print axioms LowerLinks.lower_thirteen
