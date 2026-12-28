import GapK12.All
import GapK12.Pairs

/-!
# `S(12) ≥ 522,622,408`

The certificate has slope `4428245 / 100000000` and constant `346577960 / 100000000`. All of it is checked by the kernel.
-/

namespace SuperpermLowerBounds.Tropic.GapA.GapK12

open SuperpermutationBounds

theorem conditions : ConditionsC 12 4428245 346577960 100000000 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem bound_eq : boundC 12 4428245 346577960 100000000 = 522622408 := by decide +kernel

theorem covers_length_ge : ∀ w : List (Fin 12), Covers w → 522622408 ≤ w.length := by
  have h := covers_length_ge_of_auto (p := params) facts.auto pairs (by decide) (by decide) (by decide)
    (by decide +kernel) conditions
  change ∀ w : List (Fin 12), Covers w → boundC 12 4428245 346577960 100000000 ≤ w.length at h
  rwa [bound_eq] at h

end SuperpermLowerBounds.Tropic.GapA.GapK12

#print axioms SuperpermLowerBounds.Tropic.GapA.GapK12.covers_length_ge
