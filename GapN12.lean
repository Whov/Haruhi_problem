import GapSim
import GapN12.Words1
import GapN12.Words2
import GapN12.Words3
import GapN12.Words4
import GapN12.Words5
import GapN12.Words6

/-!
# `S(12) ≥ 522,622,408`

The certificate has slope `4428245 / 100000000` and constant `346800000 / 100000000`. Compiled code (`native_decide`)
rebuilds it from its gap words and checks it; everything else is proved in the kernel.
-/

namespace GapN12

open SuperpermLowerBounds SuperpermLowerBounds.Tropic SuperpermutationBounds

def params : GapEval.P where
  k := 12
  cn := 4428245
  bn := 346800000
  q := 100000000

theorem run_eq : GapEval.run params (Words1.text ++ Words2.text ++ Words3.text ++ Words4.text ++ Words5.text ++ Words6.text) = true := by native_decide

theorem conditions : ConditionsC 12 4428245 346800000 100000000 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem bound_eq : boundC 12 4428245 346800000 100000000 = 522622408 := by decide +kernel

theorem covers_length_ge : ∀ w : List (Fin 12), Covers w → 522622408 ≤ w.length := by
  have h := Gap.covers_length_ge_of_check (p := params) (by decide) (by decide) (by decide)
    (by decide +kernel) conditions run_eq
  change ∀ w : List (Fin 12), Covers w → boundC 12 4428245 346800000 100000000 ≤ w.length at h
  rwa [bound_eq] at h

end GapN12
