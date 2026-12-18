import Run507

namespace Chain508
open SuperpermLowerBounds Stream495 Macro496 Well498 Window482 Grammar483 Cuts484 Run507
open Pair497 Literal485 Window489

theorem runCap {n : Nat} {L : pieces} (hn : 3 ≤ n) (h : S.IsWChain n L)
    {s : Tariff} (hs : Rates s) (ms : List Macro) (tail : Nat)
    (he : raw hn h = expandMacroList ms ++ List.replicate tail (0,4))
    (hr : ∀ pre ks next post, raw hn h =
        expandMacroList (pre++ks++next::post) ++ List.replicate tail (0,4) →
        (∀ x ∈ ks++[next], Binary s (token x)) →
        ((ks++[next]).map fun x => (token x).score s).sum ≤ s.run) :
    RunCap s (ms.map token) := by
  intro a r b hh hb
  rw [List.append_assoc] at hh
  obtain ⟨as,rest,hm,_,hrest⟩ := List.map_eq_append_iff.mp hh
  obtain ⟨rs,bs,heq,hmap,_⟩ := List.map_eq_append_iff.mp hrest
  subst rest
  subst ms
  subst r
  by_cases hnrs : rs = []
  · simpa [hnrs] using hs.2.2.1
  rw [← List.dropLast_append_getLast hnrs] at he ⊢
  rw [List.map_map]
  apply hr as rs.dropLast (rs.getLast hnrs) bs
  · simpa only [List.append_assoc,List.singleton_append] using he
  · rw [List.dropLast_append_getLast hnrs]
    exact fun x hx => hb _ (List.mem_map_of_mem hx)

theorem cap17 {L : pieces} (h : S.IsWChain 17 L) (hne : L ≠ [])
    (ms : List Macro) (tail : Nat)
    (he : raw (by decide) h = expandMacroList ms ++ List.replicate tail (0,4)) :
    RunCap t17 (ms.map token) := by
  apply runCap _ h rates17 ms tail he
  intro pre ks next post eq hb
  apply run17 h hne pre ks next post tail eq
  intro x hx
  have hh := hb x hx
  simp only [Binary,token,t17] at hh
  omega

theorem cap20 {L : pieces} (h : S.IsWChain 20 L) (hne : L ≠ [])
    (ms : List Macro) (tail : Nat)
    (he : raw (by decide) h = expandMacroList ms ++ List.replicate tail (0,4)) :
    RunCap t20 (ms.map token) := by
  apply runCap _ h rates20 ms tail he
  intro pre ks next post eq hb
  apply run20 h hne pre ks next post tail eq
  intro x hx
  have hh := hb x hx
  simp only [Binary,token,t20] at hh
  omega

#print axioms cap17
#print axioms cap20
end Chain508
