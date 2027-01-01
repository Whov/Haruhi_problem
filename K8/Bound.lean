import K8.Fin

namespace K8
open SuperpermLowerBounds Hunter PreimageChain IntervalBound
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-- the bound with `M = 721 + D` seams, once every number of chains is ruled out -/
theorem bound2 {D : Nat} (hD : D ≤ 51) (one : ∀ F, Counter (721+D) F reps → F.length = 0)
    (word : List (Fin 8)) (covers : SuperpermutationBounds.Covers word) : 46086 + D ≤ word.length := by
  refine lower_conditional D reps reps_apart reps_len reps_cover ?_ word covers
  intro F h
  have ne : F = [] := List.length_eq_zero_iff.mp (one F h)
  subst ne
  have v := h.value 200 420 (fun _ => 0) (fun _ _ _ => rfl) (by
    refine ⟨by omega,?_,?_⟩
    · intro x hx
      have hx : (x.len:Int) ≤ 6 := by exact_mod_cast hx
      simp only [worth, List.map_const', List.sum_replicate, smul_zero, add_zero]
      nlinarith
    · intro x y hx
      have hx : (x.len:Int) + y.len ≤ 6 := by exact_mod_cast hx.1
      simp only [worth, List.map_const', List.sum_replicate, smul_zero, add_zero]
      nlinarith)
  simp [total, useCount] at v
  have : (D:Int) ≤ 51 := by exact_mod_cast hD
  push_cast at v
  omega


end K8
