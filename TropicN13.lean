import LowerBounds.TropicNative
import TropicN13Words

/-!
# `S(13) ≥ 6,746,627,287`

The certificate has slope `16463750 / 100000000` and constant `665987500 / 100000000`. Compiled code (`native_decide`)
rebuilds it from its forbidden words and checks it; everything else is proved in the kernel.
-/

namespace TropicN13

open SuperpermLowerBounds SuperpermLowerBounds.Tropic SuperpermutationBounds

def params : TropicEval.Params where
  k := 13
  Dt := 3
  cn := 16463750
  bn := 665987500
  q := 100000000
  bias := 1099511627776

theorem run_eq : TropicEval.run params 3 100000 text = true := by native_decide

theorem conditions : ConditionsC 13 16463750 665987500 100000000 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem bound_eq : boundC 13 16463750 665987500 100000000 = 6746627287 := by decide +kernel

theorem covers_length_ge : ∀ w : List (Fin 13), Covers w → 6746627287 ≤ w.length := by
  have h := Native.covers_length_ge_of_checkAll (p := params) run_eq conditions
  change ∀ w : List (Fin 13), Covers w → boundC 13 16463750 665987500 100000000 ≤ w.length at h
  rwa [bound_eq] at h

end TropicN13
