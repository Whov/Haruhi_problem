import Cap504
import Aggregate480

namespace Price506
open Parse503 Cap504 Defect464 Pack474 Partition467

theorem good_of_caps (P g : Nat) (xs : List Nat)
    (hc : ∀ x ∈ xs, x+2 ≤ P) (hd : Directional g xs) : Good P g xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => exact hc x (by simp)
    | cons y ys =>
      exact ⟨hc x (by simp),hd.1,ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)) hd.2⟩

theorem directional_complete {α : Type} {p : List α} {raw extra : List Nat}
    (g : Nat) (xs : List Nat) (t : Nat) (a : List Nat)
    (hg : 3 ≤ g) (hp : p.length = 3*g+1) (hn : Literal470.NoRepeat p raw)
    (hd : Directional g xs) (eq : raw = a ++ render g xs t ++ extra)
    (hex : ∃ e b, e ≤ 2 ∧ extra = List.replicate (3*g-3) 0 ++ e::b) :
    Directional g (xs++[t]) := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil =>
      have he : raw = a ++ gap g x ++ lrep g t ++ extra := by
        simpa [render,List.append_assoc] using eq
      exact ⟨directional_tail g x t hg hp hn he hex,trivial⟩
    | cons y ys =>
      refine ⟨hd.1,ih (a++gap g x) hd.2 ?_⟩
      simpa [render,List.append_assoc] using eq

theorem first_le (g x : Nat) (xs : List Nat)
    (h : Directional g (x::xs)) : ∀ y ys, xs = y::ys → g ≤ x → y+2 ≤ g := by
  intro y ys e hx
  subst xs
  exact h.1 hx

theorem packed_input {α : Type} {p : List α} {raw : List Nat} {held : α}
    (g x : Nat) (xs : List Nat) (t : Nat)
    (hP : g+2 ≤ P g) (hx : x < P g) (ht : t+2 ≤ P g)
    (hxs : ∀ y ∈ xs, y+2 ≤ P g)
    (hdir : Directional g ((x::xs)++[t]))
    (eq : raw = render g (x::xs) t ++ [0])
    (_hn : (Join471.Trace471.rows held p raw).Nodup) :
    ∃ ys N d,
      (actual g ys ++ [0]) <:+: raw ∧ Pack (P g) g ys N d ∧
      (x::xs).length+1 ≤ 2*N+1 ∧
      2*((x::xs).sum+t+(x::xs).length+1)+2*d ≤
        (P g+g-2)*((x::xs).length+1)+(P g-g+2) := by
  have hmem : ∀ y ∈ xs++[t], y+2 ≤ P g := by
    intro y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact hxs y hy
    · simpa using (List.mem_singleton.mp hy) ▸ ht
  have hd : Directional g (x::(xs++[t])) := hdir
  have hd' : Directional g (xs++[t]) := by
    cases xs <;> exact hd.2
  have hh := good_of_caps (P g) g _ hmem hd'
  obtain ⟨N,d,hpack,hlen,hwidth⟩ :=
    capped_actual_pack (P g) g x (xs++[t]) hP (by omega) hh (first_le g x _ hd)
  refine ⟨(min x (P g-2)::xs)++[t],N,d,?_,hpack,?_,?_⟩
  · rw [eq]
    exact clip_actual g x xs t (by omega)
  · simpa [List.length_append] using hlen
  · simpa [List.sum_append,List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hwidth

theorem price5 {α : Type} {p : List α} {raw : List Nat} {held : α}
    (x : Nat) (xs : List Nat) (t : Nat) (hp : p.length = 16)
    (hx : x < P 5) (ht : t+2 ≤ P 5)
    (hxs : ∀ y ∈ xs, y+2 ≤ P 5)
    (hdir : Directional 5 ((x::xs)++[t]))
    (eq : raw = render 5 (x::xs) t ++ [0])
    (hn : (Join471.Trace471.rows held p raw).Nodup) :
    (2290:ℤ)*(2*4580*((x:ℤ)+xs.sum+t+((x::xs).length:ℤ))-2*132741*((x::xs).length:ℤ))
      ≤ 1159500280 := by
  obtain ⟨ys,N,d,hraw,hpack,hG,hgap⟩ := packed_input 5 x xs t (by decide) hx ht hxs hdir eq hn
  have hh := Aggregate480.score5 held hp hn hraw hpack hG hgap
  simpa [List.sum_cons,Nat.cast_add,add_assoc] using hh

theorem price6 {α : Type} {p : List α} {raw : List Nat} {held : α}
    (x : Nat) (xs : List Nat) (t : Nat) (hp : p.length = 19)
    (hx : x < P 6) (ht : t+2 ≤ P 6)
    (hxs : ∀ y ∈ xs, y+2 ≤ P 6)
    (hdir : Directional 6 ((x::xs)++[t]))
    (eq : raw = render 6 (x::xs) t ++ [0])
    (hn : (Join471.Trace471.rows held p raw).Nodup) :
    (1889:ℤ)*(2*3778*((x:ℤ)+xs.sum+t+((x::xs).length:ℤ))-2*154793*((x::xs).length:ℤ))
      ≤ 1119670748 := by
  obtain ⟨ys,N,d,hraw,hpack,hG,hgap⟩ := packed_input 6 x xs t (by decide) hx ht hxs hdir eq hn
  have hh := Aggregate480.score6 held hp hn hraw hpack hG hgap
  simpa [List.sum_cons,Nat.cast_add,add_assoc] using hh

theorem count_build (xs : List Nat) (t : Nat) :
    (build xs t).length = xs.sum+t+xs.length ∧ (build xs t).count false = xs.length := by
  induction xs with
  | nil => simp [build,List.count_replicate]
  | cons x xs ih =>
    have he : build (x::xs) t = List.replicate x true ++ [false] ++ build xs t := by
      simp [build,List.append_assoc]
    rw [he]
    simp [List.count_append,List.count_replicate,ih.1,ih.2]
    omega

theorem positive_geometry {α : Type} {p q : List α} {a b : α}
    (g x : Nat) (xs : List Nat) (t : Nat) (extra : List Nat)
    (hg : 3 ≤ g) (hx : 0 < x) (hp : p.length = 3*g+1) (hq : q.length = 3*g+1)
    (hn : (Join471.Trace471.rows a p (render g (x::xs) t ++ [0])).Nodup)
    (he : (Join471.Trace471.rows b q (render g (x::xs) t ++ extra)).Nodup)
    (hex : ∃ e z, e ≤ 2 ∧ extra = List.replicate (3*g-3) 0 ++ e::z) :
    x < P g ∧ t+2 ≤ P g ∧ (∀ y ∈ xs, y+2 ≤ P g) ∧
      Directional g ((x::xs)++[t]) := by
  have h1 := Join471.Trace471.noRepeat_of_trace a p _ hn
  have h2 := Join471.Trace471.noRepeat_of_trace b q _ he
  obtain ⟨hc,_,hd⟩ := all_gap_caps g (x::xs) t [] hg hp h1 (by simp)
  obtain ⟨hs,ht⟩ := after_positive_opening g x xs t hg hp h1 hx (a := []) (by simp)
  exact ⟨hc x (by simp),by omega,fun y hy => by have := hs y hy; omega,
    directional_complete g (x::xs) t [] hg hq h2 hd (by simp) hex⟩

theorem positive_price5 {α : Type} {p q : List α} {a b : α}
    (x : Nat) (xs : List Nat) (t : Nat) (extra : List Nat)
    (hx : 0 < x) (hp : p.length = 16) (hq : q.length = 16)
    (hn : (Join471.Trace471.rows a p (render 5 (x::xs) t ++ [0])).Nodup)
    (he : (Join471.Trace471.rows b q (render 5 (x::xs) t ++ extra)).Nodup)
    (hex : ∃ e z, e ≤ 2 ∧ extra = List.replicate 12 0 ++ e::z) :
    (2290:ℤ)*(2*4580*((x:ℤ)+xs.sum+t+((x::xs).length:ℤ))-2*132741*((x::xs).length:ℤ))
      ≤ 1159500280 := by
  obtain ⟨hc,ht,hxs,hd⟩ := positive_geometry 5 x xs t extra (by decide) hx hp hq hn he hex
  exact price5 x xs t hp hc ht hxs hd rfl hn

#print axioms positive_price5
theorem positive_price6 {α : Type} {p q : List α} {a b : α}
    (x : Nat) (xs : List Nat) (t : Nat) (extra : List Nat)
    (hx : 0 < x) (hp : p.length = 19) (hq : q.length = 19)
    (hn : (Join471.Trace471.rows a p (render 6 (x::xs) t ++ [0])).Nodup)
    (he : (Join471.Trace471.rows b q (render 6 (x::xs) t ++ extra)).Nodup)
    (hex : ∃ e z, e ≤ 2 ∧ extra = List.replicate 15 0 ++ e::z) :
    (1889:ℤ)*(2*3778*((x:ℤ)+xs.sum+t+((x::xs).length:ℤ))-2*154793*((x::xs).length:ℤ))
      ≤ 1119670748 := by
  obtain ⟨hc,ht,hxs,hd⟩ := positive_geometry 6 x xs t extra (by decide) hx hp hq hn he hex
  exact price6 x xs t hp hc ht hxs hd rfl hn

#print axioms positive_price6
#print axioms positive_geometry
#print axioms price5
#print axioms price6
#print axioms count_build
#print axioms packed_input
#print axioms directional_complete
end Price506
