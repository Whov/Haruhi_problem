import Trace500
import Well498

namespace Binary501
open Macro496 Pair497 Well498 Trace500 Stream495 Window489 Literal485 SuperpermLowerBounds
open Join471.Trace471 FixedHeld447 Defect464 Grammar483 Window482 Cuts484

theorem raw_trace {n : Nat} (hn : 3 ≤ n) {L : pieces} (h : S.IsWChain n L) (hne : L ≠ [])
    (pre mid post : List Sym) (eq : raw hn h = pre++mid++post)
    (hm : ∀ x ∈ mid, x.2 = 4) :
    ∃ p a, p.length = n-1 ∧ entry L pre.length = p++[a] ∧
      let ds := mid.map Prod.fst ++ [deficit n L (pre.length+mid.length)]
      ((L.drop pre.length).take ds.length).flatten = rows a p ds ∧ (rows a p ds).Nodup := by
  have hcount := congrArg List.length eq
  simp only [raw_length,List.length_append] at hcount
  have hget (j : Nat) (hj : j < mid.length) :
      ∃ hb : pre.length+j < (raw hn h).length, (raw hn h)[pre.length+j]'hb = mid[j] := by
    have hb : pre.length+j < (raw hn h).length := by rw [raw_length]; omega
    refine ⟨hb,?_⟩
    have ha : pre.length+j < (pre++mid).length := by simp; omega
    have hu : pre.length ≤ pre.length+j := by omega
    have hh : (pre++mid++post)[pre.length+j]'(by simp; omega) = mid[j] := by
      rw [List.getElem_append_left ha,List.getElem_append_right hu]
      simp
    simpa only [eq] using hh
  have hL := List.length_pos_of_ne_nil hne
  obtain ⟨p,a,hp,he,_⟩ := row_piece hn h pre.length (by omega)
  let ds := mid.map Prod.fst ++ [deficit n L (pre.length+mid.length)]
  have hlen : ds.length = mid.length+1 := by simp [ds]
  have hdef : ∀ j (hj : j < ds.length), deficit n L (pre.length+j) = ds[j] := by
    intro j hj
    by_cases hjm : j < mid.length
    · obtain ⟨hb,hh⟩ := hget j hjm
      have hr := (raw_get hn h (pre.length+j) hb).1
      rw [hh] at hr
      simpa [ds,List.getElem_append_left (show j < (mid.map Prod.fst).length by simpa)] using hr.symm
    · have hj' : j = mid.length := by omega
      subst j
      simp [ds,List.getElem_append_right (show (mid.map Prod.fst).length ≤ mid.length by simp)]
  have hstep : ∀ j, j+1 < ds.length → entry L (pre.length+j+1) =
      step (deficit n L (pre.length+j)) 4 (entry L (pre.length+j)) := by
    intro j hj
    have hjm : j < mid.length := by omega
    obtain ⟨hb,hh⟩ := hget j hjm
    obtain ⟨hd,_,hs⟩ := raw_get hn h (pre.length+j) hb
    rw [hh] at hd hs
    rw [hd,hm _ (List.getElem_mem hjm)] at hs
    exact hs
  exact ⟨p,a,hp,he,actual_trace hn h ds _ _ _ hp he (by omega) hdef hstep,
    actual_trace_nodup hn h ds _ _ _ hp he (by omega) hdef hstep⟩

def binaryWord (g : Nat) (x : Macro) :=
  if x.1 = 3*g-2 then longWord (3*g) else shortWord (3*g)

theorem binary_render (g : Nat) (ms : List Macro)
    (hb : ∀ x ∈ ms, x.2.1 = 2 ∧ x.2.2 = 4 ∧ (x.1 = 3*g-2 ∨ x.1 = 3*g-3)) :
    (expandMacroList ms).map Prod.fst = ms.flatMap (binaryWord g) ∧
      ∀ y ∈ expandMacroList ms, y.2 = 4 := by
  induction ms with
  | nil => simp [expandMacroList]
  | cons x xs ih =>
    obtain ⟨hd,ht,hm⟩ := hb x (by simp)
    obtain ⟨h1,h2⟩ := ih (fun z hz => hb z (by simp [hz]))
    have hx : (expandSym x.1 x.2.1 x.2.2).map Prod.fst = binaryWord g x := by
      by_cases hx : x.1 = 3*g-2
      · simp [expandSym,binaryWord,hx,hd,longWord,List.map_replicate]
      · have hx' := hm.resolve_left hx
        rw [binaryWord,if_neg hx]; simp [expandSym,hx',hd,shortWord,List.map_replicate]
    change ((expandSym x.1 x.2.1 x.2.2 ++ expandMacroList xs).map Prod.fst = _) ∧
      ∀ y ∈ expandSym x.1 x.2.1 x.2.2 ++ expandMacroList xs, y.2 = 4
    refine ⟨by simp [hx,h1],?_⟩
    intro y hy
    rcases List.mem_append.mp hy with hy|hy
    · simp [expandSym,ht] at hy
      rcases hy with ⟨_,rfl⟩|rfl <;> simp
    · exact h2 y hy

theorem binary_trace {g : Nat} (hg : 1 ≤ g) {L : pieces}
    (h : S.IsWChain (3*g+2) L) (hne : L ≠ [])
    (pre ms post : List Macro) (tail : Nat)
    (eq : raw (by omega) h = expandMacroList (pre++ms++post) ++ List.replicate tail (0,4))
    (hb : ∀ x ∈ ms, x.2.1 = 2 ∧ x.2.2 = 4 ∧ (x.1 = 3*g-2 ∨ x.1 = 3*g-3)) :
    ∃ p a, p.length = 3*g+1 ∧
      let i := (expandMacroList pre).length
      let d := deficit (3*g+2) L (i+(expandMacroList ms).length)
      let ds := ms.flatMap (binaryWord g) ++ [d]
      ((L.drop i).take ds.length).flatten = rows a p ds ∧ (rows a p ds).Nodup := by
  obtain ⟨hr,hm⟩ := binary_render g ms hb
  have eq' : raw (by omega) h = expandMacroList pre ++ expandMacroList ms ++
      (expandMacroList post ++ List.replicate tail (0,4)) := by
    simpa only [expandMacroList,List.flatMap_append,List.append_assoc] using eq
  obtain ⟨p,a,hp,_,hs⟩ := raw_trace (by omega) h hne _ _ _ eq' hm
  refine ⟨p,a,by omega,?_⟩
  simpa only [hr] using hs

theorem binary_trace_full_endpoint {g : Nat} (hg : 1 ≤ g) {L : pieces}
    (h : S.IsWChain (3*g+2) L) (hne : L ≠ [])
    (pre ms : List Macro) (next : Macro) (post : List Macro) (tail : Nat)
    (eq : raw (by omega) h =
      expandMacroList (pre++ms++next::post) ++ List.replicate tail (0,4))
    (hb : ∀ x ∈ ms, x.2.1 = 2 ∧ x.2.2 = 4 ∧ (x.1 = 3*g-2 ∨ x.1 = 3*g-3))
    (hp : 0 < next.1) :
    ∃ p a, p.length = 3*g+1 ∧
      let ds := ms.flatMap (binaryWord g) ++ [0]
      (((L.drop (expandMacroList pre).length).take ds.length).flatten = rows a p ds) ∧
      (rows a p ds).Nodup := by
  have eq' : raw (by omega) h =
      (expandMacroList pre ++ expandMacroList ms) ++
      expandSym next.1 next.2.1 next.2.2 ++
      (expandMacroList post ++ List.replicate tail (0,4)) := by
    cases next with
    | mk m r =>
      cases r
      simpa [expandMacroList,List.flatMap_append,List.append_assoc] using eq
  have ha := at_of_factor (by omega) h _ _ next.1 next.2.1 next.2.2 eq'
  have hd := ha.first_deficit
  simp only [if_neg (by omega : next.1 ≠ 0), List.length_append] at hd
  obtain ⟨p,a,hlen,ht⟩ := binary_trace hg h hne pre ms (next::post) tail eq hb
  refine ⟨p,a,hlen,?_⟩
  simpa only [hd] using ht

#print axioms binary_trace_full_endpoint
#print axioms raw_trace
#print axioms binary_trace
end Binary501
