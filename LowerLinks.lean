import AlmanacDefs
import GapK11

/-! The Almanac template for the eleven-symbol bound. -/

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

/-- Every superpermutation on 11 symbols has at least 43,917,906 letters. -/
theorem lower_eleven : Almanac.LowerBoundAt 11 43917906 := fun w hw =>
  SuperpermLowerBounds.Tropic.GapA.GapK11.covers_length_ge w
    ((covers_iff_isSuperpermutation w).mpr hw)

end LowerLinks

#print axioms LowerLinks.lower_eleven
