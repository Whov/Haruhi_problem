import Macro496
namespace Pair497
open Stream495 Window489 Literal485 SuperpermLowerBounds Zero492 One490 Extra494 Macro496

abbrev Sym := Nat × Nat
abbrev Macro := Nat × Nat × Nat

structure At (n : Nat) (L : pieces) (start : Nat) (x : Macro) : Prop where
  inside : start+x.1+1 < L.length
  sweep : ∀ j < x.1, entry L (start+j+1) = E (entry L (start+j))
  full : ∀ j < x.1, size L (start+j) = n-1
  deficit_eq : deficit n L (start+x.1) = x.2.1
  mode : x.2.2 < 5
  seam : entry L (start+x.1+1) = step x.2.1 x.2.2 (entry L (start+x.1))

theorem at_of_factor {n : Nat} {L : pieces} (hk : 3 ≤ n) (h : S.IsWChain n L)
    (pre post : List Sym) (m d t : Nat)
    (eq : raw hk h = pre ++ expandSym m d t ++ post) :
    At n L pre.length (m,d,t) := by
  have hc := congrArg List.length eq
  simp [expandSym] at hc
  have he : raw hk h = pre ++ List.replicate m (0,4) ++ (d,t)::post := by
    simpa [expandSym,List.append_assoc] using eq
  obtain ⟨hs,hd,ht,hr⟩ := sweep_at hk h pre post m d t he
  refine ⟨by omega,hs,?_,hd.symm,ht,hr⟩
  intro j hj
  have hb : pre.length+j < (raw hk h).length := by rw [raw_length]; omega
  have hb' : pre.length+j < (pre ++ (List.replicate m (0,4) ++ (d,t)::post)).length := by simp; omega
  have hl : pre.length ≤ pre.length+j := by omega
  have hrep : j < (List.replicate m (0,4)).length := by simpa using hj
  have hv : (pre ++ (List.replicate m (0,4) ++ (d,t)::post))[pre.length+j]'hb' = (0,4) := by
    rw [List.getElem_append_right hl]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left hrep]
    simp
  have hv' : (raw hk h)[pre.length+j]'hb = (0,4) := by simpa only [he,List.append_assoc] using hv
  have hd' := (raw_get hk h _ hb).1
  rw [hv'] at hd'
  have hi : pre.length+j < L.length := by omega
  have hmax := h.size_le L[pre.length+j] (List.getElem_mem hi)
  rw [← size_valid _ hi] at hmax
  simp [deficit] at hd'
  omega

theorem adjacent_at {n : Nat} {L : pieces} (hk : 3 ≤ n) (h : S.IsWChain n L)
    (a b : List Macro) (x y : Macro) (tail : Nat)
    (eq : raw hk h = expandMacroList (a++x::y::b) ++ List.replicate tail (0,4)) :
    At n L (expandMacroList a).length x ∧
    At n L ((expandMacroList a).length+x.1+1) y := by
  obtain ⟨m,d,t⟩ := x
  obtain ⟨j,e,u⟩ := y
  let pre := expandMacroList a
  let post := expandMacroList b ++ List.replicate tail (0,4)
  have e1 : raw hk h = pre ++ expandSym m d t ++ (expandSym j e u ++ post) := by
    simpa [pre,post,expandMacroList,List.flatMap_append,expandSym,List.append_assoc] using eq
  have e2 : raw hk h = (pre ++ expandSym m d t) ++ expandSym j e u ++ post := by
    simpa [List.append_assoc] using e1
  refine ⟨at_of_factor hk h pre _ m d t e1,?_⟩
  have hm := at_of_factor hk h (pre ++ expandSym m d t) post j e u e2
  simpa [pre,expandSym,Nat.add_assoc] using hm

theorem At.first_deficit {n : Nat} {L : pieces} {i : Nat} {x : Macro}
    (hx : At n L i x) : deficit n L i = if x.1 = 0 then x.2.1 else 0 := by
  by_cases hm : x.1 = 0
  · simpa [hm] using hx.deficit_eq
  · have hs := hx.full 0 (by omega)
    simp only [Nat.add_zero] at hs
    simp [deficit,hm,hs]

theorem no_extra_pair {n : Nat} (hn : 6 ≤ n) {L : pieces} (h : S.IsWChain n L)
    {i : Nat} {x y : Macro}
    (hx : At n L i x) (hy : At n L (i+x.1+1) y)
    (hd : x.2.1 = 2) (ht : x.2.2 = 4) :
    ¬ (y.1 = n-3 ∧ y.2.1 = 2) := by
  have hs := hx.seam
  rw [hd,ht] at hs
  have nout := no_extra_token_follower hn h (i+x.1) y.1 (by have := hy.inside; omega) hs hy.sweep
  rintro ⟨hm,he⟩
  apply nout
  exact ⟨hm,hy.deficit_eq.trans he⟩

theorem zero_pair {n : Nat} (hn : 6 ≤ n) {L : pieces} (h : S.IsWChain n L)
    {i : Nat} {x y : Macro} (hx : At n L i x) (hy : At n L (i+x.1+1) y)
    (hd : x.2.1 = 0) (ht : x.2.2 < 4) :
    y.1 = 0 ∧ 2 ≤ y.2.1 ∧ (0 < x.1 → 3 ≤ y.2.1) := by
  have hi : i+x.1+1 < L.length := hx.inside
  have hs := hx.seam
  rw [hd] at hs
  have hf : size L (i+x.1) = n-1 := by
    have hz := hx.deficit_eq
    rw [hd] at hz
    have hh : i+x.1 < L.length := by omega
    have hle := h.size_le L[i+x.1] (List.getElem_mem hh)
    rw [← size_valid (i+x.1) (by omega)] at hle
    unfold deficit at hz
    omega
  have hb := actual_zero_exit (by omega) h (i+x.1) x.2.2 hi ht hf hs
  change 2 ≤ deficit n L (i+x.1+1) at hb
  rw [hy.first_deficit] at hb
  split at hb
  next hm =>
    refine ⟨hm,hb,?_⟩
    intro hp
    let j := i+(x.1-1)
    have h1 : j+1 = i+x.1 := by dsimp [j]; omega
    have h2 : j+2 = i+x.1+1 := by omega
    have hr := hx.sweep (x.1-1) (by omega)
    have hg := hx.full (x.1-1) (by omega)
    change size L j = n-1 at hg
    change entry L (j+1) = E (entry L j) at hr
    have he := actual_zero_exit_after_E (by omega) h j x.2.2 (by omega) ht hg
      (by simpa only [h1] using hf) hr (by simpa only [h1,h2] using hs)
    change 3 ≤ deficit n L (j+2) at he
    rw [h2,hy.first_deficit,if_pos hm] at he
    exact he
  next => omega

theorem one_pair {n : Nat} (hn : 6 ≤ n) {L : pieces} (h : S.IsWChain n L)
    {i : Nat} {x y : Macro} (hx : At n L i x) (hy : At n L (i+x.1+1) y)
    (hd : x.2.1 = 1) (hp : 0 < x.1) :
    x.2.2 = 1 ∧ y.1 = 0 ∧ 2 ≤ y.2.1 := by
  let j := i+(x.1-1)
  have h1 : j+1 = i+x.1 := by dsimp [j]; omega
  have h2 : j+2 = i+x.1+1 := by omega
  have hg := hx.full (x.1-1) (by omega)
  change size L j = n-1 at hg
  have hr := hx.sweep (x.1-1) (by omega)
  change entry L (j+1) = E (entry L j) at hr
  have hf : size L (j+1) = n-2 := by
    rw [h1]
    have hz := hx.deficit_eq
    rw [hd] at hz
    unfold deficit at hz
    omega
  have hs := hx.seam
  rw [hd] at hs
  have hi := hx.inside
  obtain ⟨ht,he⟩ := actual_one_after_E (by omega) h j x.2.2 (by omega) hx.mode
    hg hf hr (by simpa only [h1,h2] using hs)
  change 2 ≤ deficit n L (j+2) at he
  rw [h2,hy.first_deficit] at he
  split at he
  next hm => exact ⟨ht,hm,he⟩
  next => omega

#print axioms zero_pair
#print axioms one_pair
#print axioms adjacent_at
#print axioms At.first_deficit
#print axioms no_extra_pair
end Pair497
