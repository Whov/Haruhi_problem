import Price506
namespace Run507
open Parse503 Cap504 Defect464 Pack474 Price506
open Join471.Trace471 FixedHeld447 Literal470
theorem rows_suffix {α : Type} (a : α) (p : List α) (pre rest : List Nat)
    (h : (rows a p (pre++rest)).Nodup) :
    (rows a (walk p pre) rest).Nodup := by
  rw [rows_append] at h
  exact (List.nodup_append.mp h).2.1

theorem all_price5 {α : Type} {a b : α} (xs : List Nat) (t : Nat) (extra : List Nat)
    (p q : List α) (hp : p.length = 16) (hq : q.length = 16)
    (hn : (rows a p (render 5 xs t ++ [0])).Nodup)
    (he : (rows b q (render 5 xs t ++ extra)).Nodup)
    (hex : ∃ e z, e ≤ 2 ∧ extra = List.replicate 12 0 ++ e::z) :
    (2290:ℤ)*(2*4580*((xs.sum:ℤ)+t+(xs.length:ℤ))-2*132741*(xs.length:ℤ)) ≤ 1159500280 := by
  induction xs generalizing p q with
  | nil =>
    have h1 := noRepeat_of_trace a p _ hn
    have ht : t < 55 :=
      pure_trailing 5 t (by decide) hp h1 (a:=[]) (by simp [render])
    simp
    omega
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst x
      have h1 : (rows a p (shortWord 15 ++ (render 5 xs t ++ [0]))).Nodup := by
        simpa [render,gap,lrep,repeated,List.append_assoc] using hn
      have h2 : (rows b q (shortWord 15 ++ (render 5 xs t ++ extra))).Nodup := by
        simpa [render,gap,lrep,repeated,List.append_assoc] using he
      have h := ih _ _ ((walk_len _ _).trans hp) ((walk_len _ _).trans hq)
        (rows_suffix _ _ _ _ h1) (rows_suffix _ _ _ _ h2)
      simp only [List.sum_cons,zero_add,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
    · have h := positive_price5 x xs t extra (by omega) hp hq hn he hex
      simpa [List.sum_cons,Nat.cast_add,add_assoc] using h
#print axioms all_price5
theorem all_price6 {α : Type} {a b : α} (xs : List Nat) (t : Nat) (extra : List Nat)
    (p q : List α) (hp : p.length = 19) (hq : q.length = 19)
    (hn : (rows a p (render 6 xs t ++ [0])).Nodup)
    (he : (rows b q (render 6 xs t ++ extra)).Nodup)
    (hex : ∃ e z, e ≤ 2 ∧ extra = List.replicate 15 0 ++ e::z) :
    (1889:ℤ)*(2*3778*((xs.sum:ℤ)+t+(xs.length:ℤ))-2*154793*(xs.length:ℤ)) ≤ 1119670748 := by
  induction xs generalizing p q with
  | nil =>
    have h1 := noRepeat_of_trace a p _ hn
    have ht : t < 78 :=
      pure_trailing 6 t (by decide) hp h1 (a:=[]) (by simp [render])
    simp
    omega
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst x
      have h1 : (rows a p (shortWord 18 ++ (render 6 xs t ++ [0]))).Nodup := by
        simpa [render,gap,lrep,repeated,List.append_assoc] using hn
      have h2 : (rows b q (shortWord 18 ++ (render 6 xs t ++ extra))).Nodup := by
        simpa [render,gap,lrep,repeated,List.append_assoc] using he
      have h := ih _ _ ((walk_len _ _).trans hp) ((walk_len _ _).trans hq)
        (rows_suffix _ _ _ _ h1) (rows_suffix _ _ _ _ h2)
      simp only [List.sum_cons,zero_add,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
    · have h := positive_price6 x xs t extra (by omega) hp hq hn he hex
      simpa [List.sum_cons,Nat.cast_add,add_assoc] using h
#print axioms all_price6
open Pair497 Macro496 Stream495 Window489 SuperpermLowerBounds
open Binary501 Well498 Window482 Grammar483 Cuts484

def bits (g : Nat) (ms : List Macro) : List Bool := ms.map (fun x => decide (x.1 = 3*g-2))

theorem parsed_counts (g : Nat) (ms : List Macro) :
    let (xs,t) := parse (bits g ms)
    ms.length = xs.sum+t+xs.length ∧ (bits g ms).count false = xs.length := by
  cases h : parse (bits g ms) with
  | mk xs t =>
    have e := build_parse (bits g ms)
    rw [h] at e
    obtain ⟨h1,h2⟩ := count_build xs t
    rw [e] at h1 h2
    exact ⟨by simpa [bits] using h1,h2⟩

theorem traces {g : Nat} (hg : 3 ≤ g) {L : pieces} (h : S.IsWChain (3*g+2) L) (hne : L ≠ [])
    (pre ms : List Macro) (next : Macro) (post : List Macro) (tail : Nat)
    (eq : raw (by omega) h = expandMacroList (pre++ms++next::post) ++ List.replicate tail (0,4))
    (hb : ∀ x ∈ ms++[next], x.2.1 = 2 ∧ x.2.2 = 4 ∧ (x.1 = 3*g-2 ∨ x.1 = 3*g-3)) :
    let (xs,t) := parse (bits g ms)
    ∃ (p q : List Nat) (a b : Nat) (extra : List Nat), p.length = 3*g+1 ∧ q.length = 3*g+1 ∧
      (rows a p (render g xs t ++ [0])).Nodup ∧
      (rows b q (render g xs t ++ extra)).Nodup ∧
      (∃ e z, e ≤ 2 ∧ extra = List.replicate (3*g-3) 0 ++ e::z) := by
  have hn := hb next (by simp)
  have hp : 0 < next.1 := by rcases hn.2.2 with h|h <;> omega
  have he : raw (by omega) h = expandMacroList (pre++(ms++[next])++post) ++ List.replicate tail (0,4) := by
    simpa only [List.append_assoc,List.singleton_append] using eq
  obtain ⟨p,a,hp',_,h1⟩ := binary_trace_full_endpoint (by omega) h hne pre ms next post tail eq
    (fun x hx => hb x (List.mem_append_left _ hx)) hp
  obtain ⟨q,b,hq,_,h2⟩ := binary_trace (by omega) h hne pre (ms++[next]) post tail he hb
  let ds := [deficit (3*g+2) L ((expandMacroList pre).length+(expandMacroList (ms++[next])).length)]
  have hr := encode_macro g ms
  change ms.flatMap (binaryWord g) = _ at hr
  cases hparse : parse (bits g ms) with
  | mk xs t =>
    have hr' : ms.flatMap (binaryWord g) = render g xs t := by
      unfold bits at hparse
      simpa only [hparse] using hr
    rw [hr'] at h1
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,hr',List.append_assoc] at h2
    have hb' : binaryWord g next = longWord (3*g) ∨ binaryWord g next = shortWord (3*g) := by
      unfold binaryWord
      split <;> simp
    exact ⟨p,q,a,b,binaryWord g next ++ ds,hp',hq,h1,h2,reserved_binary g hg _ hb' ds⟩

theorem sum_binary {s : Tariff} {g : Nat} (hs : s.n = 3*(g:ℤ)+2)
    (hg : 3 ≤ g) (ms : List Macro)
    (hb : ∀ x ∈ ms, x.2.1 = 2 ∧ (x.1 = 3*g-2 ∨ x.1 = 3*g-3)) :
    (ms.map (fun x => (token x).score s)).sum =
      s.T*(2*s.c*(ms.length:ℤ)-2*s.q*((bits g ms).count false:ℤ)) := by
  induction ms with
  | nil => simp [bits]
  | cons x xs ih =>
    obtain ⟨hd,hm⟩ := hb x (by simp)
    have hh := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    have qe : (token x).score s =
        s.T*(2*s.c-2*s.q*(if x.1 = 3*g-2 then 0 else 1)) := by
      have h2 : (↑(3*g-2) : ℤ) = 3*(g:ℤ)-2 := by omega
      have h3 : (↑(3*g-3) : ℤ) = 3*(g:ℤ)-3 := by omega
      rcases hm with hm|hm
      · rw [if_pos hm]
        simp [Token.score,token,Escape460.price,hs,hd,hm,h2] <;> ring_nf <;> simp
      · have hh2 : x.1 ≠ 3*g-2 := by omega
        rw [if_neg hh2]
        simp [Token.score,token,Escape460.price,hs,hd,hm,h3] <;> ring_nf <;> simp
    simp only [List.map_cons,List.sum_cons,hh,qe,List.length_cons,Nat.cast_add,Nat.cast_one]
    by_cases hx : x.1 = 3*g-2 <;>
      simp [bits,hx,List.count_cons] <;> ring_nf <;> simp

#print axioms traces
#print axioms sum_binary
theorem run17 {L : pieces} (h : S.IsWChain 17 L) (hne : L ≠ [])
    (pre ms : List Macro) (next : Macro) (post : List Macro) (tail : Nat)
    (eq : raw (by decide) h = expandMacroList (pre++ms++next::post) ++ List.replicate tail (0,4))
    (hb : ∀ x ∈ ms++[next], x.2.1 = 2 ∧ x.2.2 = 4 ∧ (x.1 = 13 ∨ x.1 = 12)) :
    ((ms++[next]).map (fun x => (token x).score t17)).sum ≤ t17.run := by
  have htr := traces (g:=5) (by decide) h hne pre ms next post tail eq hb
  have hc := parsed_counts 5 ms
  cases hh : parse (bits 5 ms) with
  | mk xs t =>
    rw [hh] at htr hc
    obtain ⟨p,q,a,b,extra,hp,hq,h1,h2,he⟩ := htr
    have hrun := all_price5 xs t extra p q hp hq h1 h2 he
    have hm := sum_binary (s:=t17) (g:=5) (by decide) (by decide) ms
      (fun x hx => let hx' := hb x (List.mem_append_left _ hx); ⟨hx'.1,hx'.2.2⟩)
    have hr : (ms.map (fun x => (token x).score t17)).sum ≤ 1159500280 := by
      rw [hm,hc.1,hc.2]
      simpa [t17,Nat.cast_add] using hrun
    have hn := hb next (by simp)
    have hnext : (token next).score t17 ≤ 20976400 := by
      rcases hn.2.2 with h|h <;> norm_num [Token.score,token,Escape460.price,t17,hn.1,h]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
    have hrun' : t17.run = 1180476680 := by decide
    rw [hrun']
    omega

#print axioms run17
theorem run20 {L : pieces} (h : S.IsWChain 20 L) (hne : L ≠ [])
    (pre ms : List Macro) (next : Macro) (post : List Macro) (tail : Nat)
    (eq : raw (by decide) h = expandMacroList (pre++ms++next::post) ++ List.replicate tail (0,4))
    (hb : ∀ x ∈ ms++[next], x.2.1 = 2 ∧ x.2.2 = 4 ∧ (x.1 = 16 ∨ x.1 = 15)) :
    ((ms++[next]).map (fun x => (token x).score t20)).sum ≤ t20.run := by
  have htr := traces (g:=6) (by decide) h hne pre ms next post tail eq hb
  have hc := parsed_counts 6 ms
  cases hh : parse (bits 6 ms) with
  | mk xs t =>
    rw [hh] at htr hc
    obtain ⟨p,q,a,b,extra,hp,hq,h1,h2,he⟩ := htr
    have hrun := all_price6 xs t extra p q hp hq h1 h2 he
    have hm := sum_binary (s:=t20) (g:=6) (by decide) (by decide) ms
      (fun x hx => let hx' := hb x (List.mem_append_left _ hx); ⟨hx'.1,hx'.2.2⟩)
    have hr : (ms.map (fun x => (token x).score t20)).sum ≤ 1119670748 := by
      rw [hm,hc.1,hc.2]
      simpa [t20,Nat.cast_add] using hrun
    have hn := hb next (by simp)
    have hnext : (token next).score t20 ≤ 14273284 := by
      rcases hn.2.2 with h|h <;> norm_num [Token.score,token,Escape460.price,t20,hn.1,h]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
    have hrun' : t20.run = 1133944032 := by decide
    rw [hrun']
    omega

#print axioms run20

end Run507
