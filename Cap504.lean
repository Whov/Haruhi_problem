import Parse503

namespace Cap504
open Parse503 Defect464 Pack474 Gap502

theorem gap_end (g x : Nat) : ∃ l, gap g x = l ++ [2] := by
  exact ⟨lrep g x ++ List.replicate (3*g-3) 0,by simp [gap,shortWord,List.append_assoc]⟩

theorem long_end (g x : Nat) (hx : 0 < x) : ∃ l, lrep g x = l ++ [2] := by
  obtain ⟨y,hy⟩ : ∃ y, x = y+1 := ⟨x-1,by omega⟩
  rw [hy,lrep_add]
  exact ⟨lrep g y ++ List.replicate (3*g-2) 0,by simp [lrep,repeated,longWord,List.append_assoc]⟩

theorem interior_trailing {α : Type} {p : List α} {raw a : List Nat}
    (g t : Nat) (hg : 3 ≤ g) (hp : p.length = 3*g+1)
    (hn : Literal470.NoRepeat p raw)
    (eq : raw = a ++ [2] ++ shortWord (3*g) ++ lrep g t ++ [0]) :
    t < P g-1 := by
  by_contra! ht
  let k := P g-1
  have hh : t = k+(t-k) := by dsimp [k]; omega
  obtain ⟨b,hb⟩ := render_head_zero g hg [] (t-k)
  have hc : lrep g (t-k) ++ [0] = 0::b := by simpa [render] using hb
  apply interior_cap hg hp (show 0 ≤ 2 by decide) hn
  calc
    raw = a ++ [2] ++ shortWord (3*g) ++ lrep g t ++ [0] := eq
    _ = a ++ ([2] ++ shortWord (3*g) ++ repeated (longWord (3*g)) (P g-1)) ++ 0::b := by
      conv_lhs => rw [hh,lrep_add]
      simpa [List.append_assoc,lrep,k] using hc

theorem interior_all {α : Type} {p : List α} {raw : List Nat}
    (g : Nat) (xs : List Nat) (t : Nat) (a : List Nat)
    (hg : 3 ≤ g) (hp : p.length = 3*g+1) (hn : Literal470.NoRepeat p raw)
    (eq : raw = a ++ [2] ++ shortWord (3*g) ++ render g xs t ++ [0]) :
    (∀ x ∈ xs, x < P g-1) ∧ t < P g-1 := by
  induction xs generalizing a with
  | nil =>
    exact ⟨by simp,interior_trailing g t hg hp hn (by simpa [render] using eq)⟩
  | cons x xs ih =>
    have hu : ∃ a', raw = a' ++ [2] ++ shortWord (3*g) ++ render g xs t ++ [0] := by
      by_cases hx : x = 0
      · subst x
        let r := List.replicate (3*g-3) 0
        have hr : shortWord (3*g) = r ++ [2] := rfl
        refine ⟨a++[2]++r,?_⟩
        simpa [render,gap,lrep,repeated,List.append_assoc,hr] using eq
      · obtain ⟨l,hl⟩ := long_end g x (by omega)
        exact ⟨a++[2]++shortWord (3*g)++l,
          by simpa [render,gap,hl,List.append_assoc] using eq⟩
    obtain ⟨a',e'⟩ := hu
    obtain ⟨hc,ht⟩ := ih _ e'
    refine ⟨?_,ht⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact interior_leading g _ xs t hg hp hn eq
    · exact hc y hy

theorem after_positive_opening {α : Type} {p : List α} {raw a : List Nat}
    (g x : Nat) (xs : List Nat) (t : Nat) (hg : 3 ≤ g) (hp : p.length = 3*g+1)
    (hn : Literal470.NoRepeat p raw) (hx : 0 < x)
    (eq : raw = a ++ render g (x::xs) t ++ [0]) :
    (∀ y ∈ xs, y < P g-1) ∧ t < P g-1 := by
  obtain ⟨z,hz⟩ := long_end g x hx
  exact interior_all g xs t (a++z) hg hp hn (by simpa [render,gap,hz,List.append_assoc] using eq)

theorem after_two_gaps {α : Type} {p : List α} {raw a : List Nat}
    (g x y : Nat) (xs : List Nat) (t : Nat) (hg : 3 ≤ g) (hp : p.length = 3*g+1)
    (hn : Literal470.NoRepeat p raw)
    (eq : raw = a ++ render g (x::y::xs) t ++ [0]) :
    (∀ u ∈ xs, u < P g-1) ∧ t < P g-1 := by
  have eq' : raw = (a ++ gap g x) ++ render g (y::xs) t ++ [0] := by
    simpa [render,List.append_assoc] using eq
  by_cases hy : y = 0
  · subst y
    obtain ⟨z,hz⟩ := gap_end g x
    rw [hz] at eq'
    exact interior_all g xs t (a++z) hg hp hn
      (by simpa [render,gap,lrep,repeated,hz,List.append_assoc] using eq')
  · exact after_positive_opening g y xs t hg hp hn (by omega) eq'


theorem directional_tail {α : Type} {p : List α} {raw a extra : List Nat}
    (g x t : Nat) (hg : 3 ≤ g) (hp : p.length = 3*g+1)
    (hn : Literal470.NoRepeat p raw) (eq : raw = a ++ gap g x ++ lrep g t ++ extra)
    (hex : ∃ e b, e ≤ 2 ∧ extra = List.replicate (3*g-3) 0 ++ e::b)
    (hx : g ≤ x) : t+2 ≤ g := by
  by_contra! ht
  let r := t-(g-1)
  have hx' : x = (x-g)+g := by omega
  have ht' : t = (g-1)+r := by dsimp [r]; omega
  have hy : ∃ e b, e ≤ 2 ∧ lrep g r ++ extra = List.replicate (3*g-3) 0 ++ e::b := by
    cases h : r with
    | zero => simpa [lrep,repeated] using hex
    | succ v =>
      refine ⟨0,[2] ++ lrep g v ++ extra,by decide,?_⟩
      simp [lrep,repeated_succ,longWord,List.append_assoc,
        show 3*g-2 = (3*g-3)+1 by omega,List.replicate_succ']
  obtain ⟨e,b,he,hy⟩ := hy
  apply directional_crop hg hp he hn (pre:=a++lrep g (x-g)) (post:=b)
  calc
    raw = a ++ lrep g x ++ shortWord (3*g) ++ lrep g t ++ extra := by
      simpa [gap,List.append_assoc] using eq
    _ = (a++lrep g (x-g)) ++ lrep g g ++ shortWord (3*g) ++ lrep g (g-1) ++ (lrep g r ++ extra) := by
      conv_lhs => rw [hx',ht',lrep_add,lrep_add]
      simp only [List.append_assoc]
    _ = _ := by
      rw [hy]
      simp [Crop450.rawCrop,Crop450.longRaw,Crop450.shortRaw,lrep,repeated,longWord,shortWord,List.append_assoc]

theorem reserved_binary (g : Nat) (hg : 3 ≤ g) (w : List Nat)
    (hw : w = longWord (3*g) ∨ w = shortWord (3*g)) (rest : List Nat) :
    ∃ e b, e ≤ 2 ∧ w ++ rest = List.replicate (3*g-3) 0 ++ e::b := by
  rcases hw with rfl|rfl
  · refine ⟨0,[2]++rest,by decide,?_⟩
    simp [longWord,show 3*g-2=(3*g-3)+1 by omega,List.replicate_succ',List.append_assoc]
  · exact ⟨2,rest,by decide,by simp [shortWord,List.append_assoc]⟩

theorem actual_eq_render (g : Nat) (xs : List Nat) (t : Nat) :
    actual g (xs++[t]) = render g xs t := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs <;> simp_all [actual,render,List.append_assoc]

theorem clip_actual (g x : Nat) (xs : List Nat) (t : Nat) (hx : x ≤ P g-1) :
    (actual g ((min x (P g-2)::xs)++[t]) ++ [0]) <:+:
      (render g (x::xs) t ++ [0]) := by
  let y := min x (P g-2)
  have hy : y ≤ x := min_le_left ..
  have hxy : x = (x-y)+y := by omega
  refine ⟨lrep g (x-y),[],?_⟩
  simp only [actual_eq_render,List.append_nil]
  change lrep g (x-y) ++ (render g (y::xs) t ++ [0]) = render g (x::xs) t ++ [0]
  simp only [render,List.flatMap_cons,gap,List.append_assoc]
  rw [← List.append_assoc (lrep g (x-y)) (lrep g y),← lrep_add, Nat.sub_add_cancel hy]

#print axioms clip_actual
#print axioms directional_tail
#print axioms reserved_binary
#print axioms after_positive_opening
#print axioms after_two_gaps
end Cap504
