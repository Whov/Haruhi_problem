import Run507
import Price509
namespace Run509
open Run507 Parse503 Cap504 Defect464 Pack474
open Join471.Trace471 FixedHeld447 Literal470
open SuperpermLowerBounds Window489 Stream495 Macro496 Well498 Pair497 Window482 Grammar483
def s17 : Tariff := ⟨2058,119293,4116,17,936464088⟩
def s20 : Tariff := ⟨1745,142993,3490,20,955471260⟩
theorem all_price5 {α : Type} {a b : α} (xs : List Nat) (t : Nat) (extra : List Nat)
    (p q : List α) (hp : p.length = 16) (hq : q.length = 16)
    (hn : (rows a p (render 5 xs t ++ [0])).Nodup)
    (he : (rows b q (render 5 xs t ++ extra)).Nodup)
    (hex : ∃ e z, e ≤ 2 ∧ extra = List.replicate 12 0 ++ e::z) :
    (2058:ℤ)*(2*4116*((xs.sum:ℤ)+t+(xs.length:ℤ))-2*119293*(xs.length:ℤ)) ≤ 936464088 := by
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
    · have h := Price509.positive_price5 x xs t extra (by omega) hp hq hn he hex
      simpa [List.sum_cons,Nat.cast_add,add_assoc] using h
#print axioms all_price5
theorem all_price6 {α : Type} {a b : α} (xs : List Nat) (t : Nat) (extra : List Nat)
    (p q : List α) (hp : p.length = 19) (hq : q.length = 19)
    (hn : (rows a p (render 6 xs t ++ [0])).Nodup)
    (he : (rows b q (render 6 xs t ++ extra)).Nodup)
    (hex : ∃ e z, e ≤ 2 ∧ extra = List.replicate 15 0 ++ e::z) :
    (1745:ℤ)*(2*3490*((xs.sum:ℤ)+t+(xs.length:ℤ))-2*142993*(xs.length:ℤ)) ≤ 955471260 := by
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
    · have h := Price509.positive_price6 x xs t extra (by omega) hp hq hn he hex
      simpa [List.sum_cons,Nat.cast_add,add_assoc] using h
#print axioms all_price6
theorem run17 {L : pieces} (h : S.IsWChain 17 L) (hne : L ≠ [])
    (pre ms : List Macro) (next : Macro) (post : List Macro) (tail : Nat)
    (eq : raw (by decide) h = expandMacroList (pre++ms++next::post) ++ List.replicate tail (0,4))
    (hb : ∀ x ∈ ms++[next], x.2.1 = 2 ∧ x.2.2 = 4 ∧ (x.1 = 13 ∨ x.1 = 12)) :
    ((ms++[next]).map (fun x => (token x).score s17)).sum ≤ s17.run := by
  have htr := traces (g:=5) (by decide) h hne pre ms next post tail eq hb
  have hc := parsed_counts 5 ms
  cases hh : parse (bits 5 ms) with
  | mk xs t =>
    rw [hh] at htr hc
    obtain ⟨p,q,a,b,extra,hp,hq,h1,h2,he⟩ := htr
    have hrun := all_price5 xs t extra p q hp hq h1 h2 he
    have hm := sum_binary (s:=s17) (g:=5) (by decide) (by decide) ms
      (fun x hx => let hx' := hb x (List.mem_append_left _ hx); ⟨hx'.1,hx'.2.2⟩)
    have hr : (ms.map (fun x => (token x).score s17)).sum ≤ 936464088 := by
      rw [hm,hc.1,hc.2]
      simpa [s17,Nat.cast_add] using hrun
    have hn := hb next (by simp)
    have hnext : (token next).score s17 ≤ 16941456 := by
      rcases hn.2.2 with h|h <;> norm_num [Token.score,token,Escape460.price,s17,hn.1,h]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
    have hrun' : s17.run = 953405544 := by decide
    rw [hrun']
    omega

#print axioms run17
theorem run20 {L : pieces} (h : S.IsWChain 20 L) (hne : L ≠ [])
    (pre ms : List Macro) (next : Macro) (post : List Macro) (tail : Nat)
    (eq : raw (by decide) h = expandMacroList (pre++ms++next::post) ++ List.replicate tail (0,4))
    (hb : ∀ x ∈ ms++[next], x.2.1 = 2 ∧ x.2.2 = 4 ∧ (x.1 = 16 ∨ x.1 = 15)) :
    ((ms++[next]).map (fun x => (token x).score s20)).sum ≤ s20.run := by
  have htr := traces (g:=6) (by decide) h hne pre ms next post tail eq hb
  have hc := parsed_counts 6 ms
  cases hh : parse (bits 6 ms) with
  | mk xs t =>
    rw [hh] at htr hc
    obtain ⟨p,q,a,b,extra,hp,hq,h1,h2,he⟩ := htr
    have hrun := all_price6 xs t extra p q hp hq h1 h2 he
    have hm := sum_binary (s:=s20) (g:=6) (by decide) (by decide) ms
      (fun x hx => let hx' := hb x (List.mem_append_left _ hx); ⟨hx'.1,hx'.2.2⟩)
    have hr : (ms.map (fun x => (token x).score s20)).sum ≤ 955471260 := by
      rw [hm,hc.1,hc.2]
      simpa [s20,Nat.cast_add] using hrun
    have hn := hb next (by simp)
    have hnext : (token next).score s20 ≤ 12180100 := by
      rcases hn.2.2 with h|h <;> norm_num [Token.score,token,Escape460.price,s20,hn.1,h]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
    have hrun' : s20.run = 967651360 := by decide
    rw [hrun']
    omega


#print axioms run17
#print axioms run20
end Run509
