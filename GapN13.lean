import GapN13.All
import GapN13.Pairs

/-!
# `S(13) ≥ 6,746,627,287`

The certificate has slope `1646372 / 10000000` and constant `47344112 / 10000000`. All of it is checked by the kernel.
-/

namespace SuperpermLowerBounds.Tropic.GapA.GapN13

open SuperpermutationBounds

theorem conditions : ConditionsC 13 1646372 47344112 10000000 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem bound_eq : boundC 13 1646372 47344112 10000000 = 6746627287 := by decide +kernel

theorem covers_length_ge : ∀ w : List (Fin 13), Covers w → 6746627287 ≤ w.length := by
  have h := covers_length_ge_of_auto (p := params) facts.auto pairs (by decide) (by decide) (by decide)
    (by decide +kernel) conditions
  change ∀ w : List (Fin 13), Covers w → boundC 13 1646372 47344112 10000000 ≤ w.length at h
  rwa [bound_eq] at h

end SuperpermLowerBounds.Tropic.GapA.GapN13

#print axioms SuperpermLowerBounds.Tropic.GapA.GapN13.covers_length_ge
