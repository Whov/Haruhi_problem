import GapK11.All
import GapK11.Pairs

/-!
# `S(11) ≥ 43,917,906`

The certificate has slope `933400 / 10000000` and constant `54624800 / 10000000`. All of it is checked by the kernel.
-/

namespace SuperpermLowerBounds.Tropic.GapA.GapK11

open SuperpermutationBounds

theorem conditions : ConditionsC 11 933400 54624800 10000000 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem bound_eq : boundC 11 933400 54624800 10000000 = 43917906 := by decide +kernel

theorem covers_length_ge : ∀ w : List (Fin 11), Covers w → 43917906 ≤ w.length := by
  have h := covers_length_ge_of_auto (p := params) facts.auto pairs (by decide) (by decide) (by decide)
    (by decide +kernel) conditions
  change ∀ w : List (Fin 11), Covers w → boundC 11 933400 54624800 10000000 ≤ w.length at h
  rwa [bound_eq] at h

end SuperpermLowerBounds.Tropic.GapA.GapK11

#print axioms SuperpermLowerBounds.Tropic.GapA.GapK11.covers_length_ge
