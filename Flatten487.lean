import LocalRows486

namespace Flatten487
open Literal485 LocalRows486

theorem pairwise_cross {R : α → α → Prop} (L : List (List α))
    (h : L.flatten.Pairwise R) (i j : Nat) (hj : j < L.length) (hij : i < j)
    (a b : α) (ha : a ∈ L[i]'(by omega)) (hb : b ∈ L[j]) : R a b := by
  induction L generalizing i j with
  | nil => simp at hj
  | cons P T ih =>
    rw [List.flatten_cons,List.pairwise_append] at h
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        exact h.2.2 a (by simpa using ha) b
          (List.mem_flatten.mpr ⟨T[j]'(by simpa using hj),List.getElem_mem _,by simpa using hb⟩)
      | succ i =>
        have hj' : j < T.length := by simpa using hj
        exact ih h.2.1 i j hj' (by omega) (by simpa using ha) (by simpa using hb)

theorem noRot_of_flatten_pairwise (L : List (List (List α))) (get : Nat → List α)
    (len : Nat → Nat)
    (hsize : ∀ i, 0 < len i → i < L.length)
    (hrow : ∀ i (hi : i < L.length) u, u < len i → atRow (get i) u ∈ L[i])
    (h : L.flatten.Pairwise (fun a b => ∀ r, a.rotate r ≠ b)) :
    NoRot get len := by
  intro i j u v r hij hu hv
  have hj := hsize j (by omega)
  exact pairwise_cross L h i j hj hij _ _ (hrow i (by omega) u hu) (hrow j hj v hv) r

#print axioms noRot_of_flatten_pairwise
#print axioms pairwise_cross
end Flatten487
