import Price506
import Aggregate509
namespace Price509
open Price506 Parse503 Cap504 Defect464 Pack474 Partition467
theorem price5 {α : Type} {p : List α} {raw : List Nat} {held : α}
    (x : Nat) (xs : List Nat) (t : Nat) (hp : p.length = 16)
    (hx : x < P 5) (ht : t+2 ≤ P 5)
    (hxs : ∀ y ∈ xs, y+2 ≤ P 5)
    (hdir : Directional 5 ((x::xs)++[t]))
    (eq : raw = render 5 (x::xs) t ++ [0])
    (hn : (Join471.Trace471.rows held p raw).Nodup) :
    (2058:ℤ)*(2*4116*((x:ℤ)+xs.sum+t+((x::xs).length:ℤ))-2*119293*((x::xs).length:ℤ))
      ≤ 936464088 := by
  obtain ⟨ys,N,d,hraw,hpack,hG,hgap⟩ := packed_input 5 x xs t (by decide) hx ht hxs hdir eq hn
  have hh := Aggregate509.score5 held hp hn hraw hpack hG hgap
  simpa [List.sum_cons,Nat.cast_add,add_assoc] using hh

theorem price6 {α : Type} {p : List α} {raw : List Nat} {held : α}
    (x : Nat) (xs : List Nat) (t : Nat) (hp : p.length = 19)
    (hx : x < P 6) (ht : t+2 ≤ P 6)
    (hxs : ∀ y ∈ xs, y+2 ≤ P 6)
    (hdir : Directional 6 ((x::xs)++[t]))
    (eq : raw = render 6 (x::xs) t ++ [0])
    (hn : (Join471.Trace471.rows held p raw).Nodup) :
    (1745:ℤ)*(2*3490*((x:ℤ)+xs.sum+t+((x::xs).length:ℤ))-2*142993*((x::xs).length:ℤ))
      ≤ 955471260 := by
  obtain ⟨ys,N,d,hraw,hpack,hG,hgap⟩ := packed_input 6 x xs t (by decide) hx ht hxs hdir eq hn
  have hh := Aggregate509.score6 held hp hn hraw hpack hG hgap
  simpa [List.sum_cons,Nat.cast_add,add_assoc] using hh

theorem positive_price5 {α : Type} {p q : List α} {a b : α}
    (x : Nat) (xs : List Nat) (t : Nat) (extra : List Nat)
    (hx : 0 < x) (hp : p.length = 16) (hq : q.length = 16)
    (hn : (Join471.Trace471.rows a p (render 5 (x::xs) t ++ [0])).Nodup)
    (he : (Join471.Trace471.rows b q (render 5 (x::xs) t ++ extra)).Nodup)
    (hex : ∃ e z, e ≤ 2 ∧ extra = List.replicate 12 0 ++ e::z) :
    (2058:ℤ)*(2*4116*((x:ℤ)+xs.sum+t+((x::xs).length:ℤ))-2*119293*((x::xs).length:ℤ))
      ≤ 936464088 := by
  obtain ⟨hc,ht,hxs,hd⟩ := positive_geometry 5 x xs t extra (by decide) hx hp hq hn he hex
  exact price5 x xs t hp hc ht hxs hd rfl hn

#print axioms positive_price5
theorem positive_price6 {α : Type} {p q : List α} {a b : α}
    (x : Nat) (xs : List Nat) (t : Nat) (extra : List Nat)
    (hx : 0 < x) (hp : p.length = 19) (hq : q.length = 19)
    (hn : (Join471.Trace471.rows a p (render 6 (x::xs) t ++ [0])).Nodup)
    (he : (Join471.Trace471.rows b q (render 6 (x::xs) t ++ extra)).Nodup)
    (hex : ∃ e z, e ≤ 2 ∧ extra = List.replicate 15 0 ++ e::z) :
    (1745:ℤ)*(2*3490*((x:ℤ)+xs.sum+t+((x::xs).length:ℤ))-2*142993*((x::xs).length:ℤ))
      ≤ 955471260 := by
  obtain ⟨hc,ht,hxs,hd⟩ := positive_geometry 6 x xs t extra (by decide) hx hp hq hn he hex
  exact price6 x xs t hp hc ht hxs hd rfl hn

#print axioms positive_price6
end Price509
