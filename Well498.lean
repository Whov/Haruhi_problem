import Pair497
import Two491
import Cuts484

namespace Well498
open Pair497 Macro496 Stream495 Window489 Literal485 SuperpermLowerBounds
open Grammar483 Cuts484 Window482

theorem two_pair {n : Nat} (hn : 6 ≤ n) {L : pieces} (h : S.IsWChain n L)
    {i : Nat} {x y : Macro} (hx : At n L i x) (hy : At n L (i+x.1+1) y)
    (hd : x.2.1 = 2) (ht : x.2.2 ≠ 4) (hp : 0 < x.1)
    (hle : y.2.1 ≤ 2) : y.1 = 0 := by
  by_contra hy0
  let j := i+(x.1-1)
  have h1 : j+1 = i+x.1 := by dsimp [j]; omega
  have h2 : j+2 = i+x.1+1 := by omega
  have h3 : j+3 = i+x.1+1+1 := by omega
  have hg := hx.full (x.1-1) (by omega)
  change size L j = n-1 at hg
  have hr := hx.sweep (x.1-1) (by omega)
  change entry L (j+1) = E (entry L j) at hr
  have hf : size L (j+1) = n-3 := by
    rw [h1]
    have hz := hx.deficit_eq
    rw [hd] at hz
    unfold deficit at hz
    omega
  have hs := hx.seam
  rw [hd] at hs
  have hf2 := hy.full 0 (by omega)
  have he := hy.sweep 0 (by omega)
  simp only [Nat.add_zero] at hf2 he
  have hmode := hx.mode
  have hinside := hy.inside
  have hd3 := Two491.actual_two_after_E (by omega) h j x.2.2 (by omega)
    (by omega) hg hf (by simpa only [h2] using hf2) hr
    (by simpa only [h1,h2] using hs) (by simpa only [h2,h3] using he)
  change 3 ≤ deficit n L (j+3) at hd3
  rw [h3] at hd3
  by_cases hy1 : y.1 = 1
  · have hh := hy.deficit_eq
    rw [hy1] at hh
    omega
  · have hh := hy.full 1 (by omega)
    unfold deficit at hd3
    omega

def token (x : Macro) : Token := ⟨x.1,x.2.1,x.2.2⟩

theorem token_injective : Function.Injective token := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  cases h
  rfl

theorem pair_of_actual {n : Nat} (hn : 6 ≤ n) {L : pieces} (h : S.IsWChain n L)
    {s : Tariff} (hs : s.n = n) {i : Nat} {x y : Macro}
    (hx : At n L i x) (hy : At n L (i+x.1+1) y)
    (hcap : x.1 ≤ n-3) (hterm : ¬ (x.2.1 = 0 ∧ x.2.2 = 4)) :
    Pair s (token x) (token y) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro hp hy'
    have hx' : x.2.1 = 2 ∧ x.2.2 = 4 := by
      rcases hp with hp | hp | hp <;> simp [Binary,Short,Extra,token] at hp <;> exact ⟨by omega,hp.2.1⟩
    simp only [Extra,token,hs] at hy'
    obtain ⟨hd,ht,hm⟩ := hy'
    exact no_extra_pair hn h hx hy hx'.1 hx'.2 ⟨by omega,by omega⟩
  · intro hd
    have hd' : x.2.1 = 0 := by simpa [token] using hd
    have ht := hx.mode
    have ht' : x.2.2 < 4 := by by_contra! hh; exact hterm ⟨hd',by omega⟩
    obtain ⟨hm,hlo,hhi⟩ := zero_pair hn h hx hy hd' ht'
    simp only [token,hs]
    refine ⟨by omega,?_⟩
    by_cases hx0 : x.1 = 0
    · exact Or.inl ⟨by omega,by omega⟩
    · have hh := hhi (by omega)
      exact Or.inr ⟨by omega,by omega⟩
  · intro hd hp
    simp only [token] at hd hp ⊢
    obtain ⟨_,hm,hl⟩ := one_pair hn h hx hy (by omega) (by omega)
    exact ⟨by omega,by omega⟩
  · intro hns hd
    simp only [Nonstandard,token] at hns hd ⊢
    obtain ⟨h1,h2,h3⟩ := hns
    have h4 := two_pair hn h hx hy (by omega) h2 (by omega) (by omega)
    omega

theorem well_of_expansion {n : Nat} (hn : 6 ≤ n) {L : pieces} (h : S.IsWChain n L)
    {s : Tariff} (hs : s.n = n) {ms : List Macro} {tail : Nat}
    (eq : raw (by omega) h = expandMacroList ms ++ List.replicate tail (0,4))
    (hp : ∀ x ∈ ms, x.1 ≤ n-3 ∧ ¬ (x.2.1 = 0 ∧ x.2.2 = 4) ∧ x.2.2 < 5) :
    Well s (ms.map token) := by
  have liftMap (a : List Token) (ha : ∀ t ∈ a, ∃ x, token x = t) :
      ∃ b : List Macro, b.map token = a := by
    induction a with
    | nil => exact ⟨[],rfl⟩
    | cons t ts ih =>
      obtain ⟨x,hx⟩ := ha t (by simp)
      obtain ⟨xs,hxs⟩ := ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
      exact ⟨x::xs,by simp [hx,hxs]⟩
  have liftPart (a : List Token) (ha : ∀ t ∈ a, t ∈ ms.map token) :
      ∃ b : List Macro, b.map token = a :=
    liftMap a (fun t ht => let ⟨x,_,hx⟩ := List.mem_map.mp (ha t ht); ⟨x,hx⟩)
  refine ⟨?_,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    have hm := (hp x hx).1
    simp only [Token.valid,token,hs]
    exact ⟨by omega,by omega,by omega⟩
  · intro a x y b he
    have hall : ∃ v : List Macro, v.map token = a++x::y::b := ⟨ms,he⟩
    obtain ⟨p,hp'⟩ := liftPart a (by intro t ht; rw [he]; exact List.mem_append_left _ ht)
    obtain ⟨q,hq⟩ := liftPart b (by intro t ht; rw [he]; simp [ht])
    obtain ⟨u,_,hu⟩ := List.mem_map.mp (show x ∈ ms.map token by simp [he])
    obtain ⟨v,_,hv⟩ := List.mem_map.mp (show y ∈ ms.map token by simp [he])
    have ee : ms = p++u::v::q := by
      apply List.map_injective_iff.mpr token_injective 
      simpa [hp',hq,hu,hv] using he
    rw [ee] at eq hp
    obtain ⟨hau,hav⟩ := adjacent_at (by omega) h p q u v tail eq
    simpa [hu,hv] using pair_of_actual hn h hs hau hav (hp u (by simp)).1 (hp u (by simp)).2.1
  · intro a x y z b he
    obtain ⟨p,hp'⟩ := liftPart a (by intro t ht; rw [he]; exact List.mem_append_left _ ht)
    obtain ⟨q,hq⟩ := liftPart b (by intro t ht; rw [he]; simp [ht])
    obtain ⟨u,_,hu⟩ := List.mem_map.mp (show x ∈ ms.map token by simp [he])
    obtain ⟨v,_,hv⟩ := List.mem_map.mp (show y ∈ ms.map token by simp [he])
    obtain ⟨w,_,hw⟩ := List.mem_map.mp (show z ∈ ms.map token by simp [he])
    have ee : ms = p++u::v::w::q := by
      apply List.map_injective_iff.mpr token_injective 
      simpa [hp',hq,hu,hv,hw] using he
    rw [ee] at eq hp
    obtain ⟨hav,haw⟩ := adjacent_at (by omega) h (p++[u]) q v w tail
      (by simpa [List.append_assoc] using eq)
    have H := (pair_of_actual hn h hs hav haw (hp v (by simp)).1 (hp v (by simp)).2.1).2.1
    intro _ hz
    have H' := H (by simpa [hv] using hz)
    rw [hw] at H'
    obtain ⟨hm,hh⟩ := H'
    exact ⟨hm,by rcases hh with hh|hh <;> omega⟩

theorem well_of_chain {n : Nat} (hn : 6 ≤ n) {L : pieces} (h : S.IsWChain n L)
    (hne : L ≠ []) {s : Tariff} (hs : s.n = n) :
    ∃ ms tail, raw (by omega) h = expandMacroList ms ++ List.replicate tail (0,4) ∧
      tail ≤ n-3 ∧ Well s (ms.map token) := by
  obtain ⟨ms,tail,he,ht,hp⟩ := macros_of_source (by omega) h hne
  exact ⟨ms,tail,he,ht,well_of_expansion hn h hs he hp⟩

#print axioms well_of_chain
#print axioms two_pair
#print axioms well_of_expansion
end Well498
