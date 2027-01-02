import PFast
import PMachC

/-! The loop with a stack says the same about real chains as the recursive search. -/
set_option linter.all false
set_option linter.deprecated false
namespace Priced
open CoverToChains SuperpermLowerBounds Hunter PreimageChain IntervalBound

theorem byte_eq (s : ByteArray) (p : Nat) : byte s p = (look s p).toUInt64 := by
  unfold byte look; split <;> rfl

/-! ### Stack entries -/
section
variable {y e v tag : UInt64} (hy : y.toNat < 65536) (he : e.toNat < 8) (ht : tag.toNat < 512) (hv : v.toNat < 2^30)
include hy he ht hv

theorem item_val : (y + 65536*(e + 8*(tag + 512*v))).toNat = y.toNat + 65536*(e.toNat + 8*(tag.toNat + 512*v.toNat)) := by
  have a : (512*v).toNat = 512*v.toNat := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by change 512*v.toNat < _; omega)
  have b : (tag + 512*v).toNat = tag.toNat + 512*v.toNat := by
    rw [UInt64.toNat_add, a]; exact Nat.mod_eq_of_lt (by omega)
  have c : (8*(tag + 512*v)).toNat = 8*(tag.toNat + 512*v.toNat) := by
    rw [UInt64.toNat_mul, b]; exact Nat.mod_eq_of_lt (by change 8*(tag.toNat + 512*v.toNat) < _; omega)
  have d : (e + 8*(tag + 512*v)).toNat = e.toNat + 8*(tag.toNat + 512*v.toNat) := by
    rw [UInt64.toNat_add, c]; exact Nat.mod_eq_of_lt (by omega)
  have f : (65536*(e + 8*(tag + 512*v))).toNat = 65536*(e.toNat + 8*(tag.toNat + 512*v.toNat)) := by
    rw [UInt64.toNat_mul, d]; exact Nat.mod_eq_of_lt (by change 65536*(e.toNat + 8*(tag.toNat + 512*v.toNat)) < _; omega)
  rw [UInt64.toNat_add, f]; exact Nat.mod_eq_of_lt (by omega)

theorem item_out : itemY (item y e v tag).toUInt64 = y ∧ itemE (item y e v tag).toUInt64 = e ∧
    itemV (item y e v tag).toUInt64 = v ∧ itemT (item y e v tag).toUInt64 = tag := by
  have h := item_val hy he ht hv
  unfold item itemY itemE itemV itemT
  rw [show ((y + 65536*(e + 8*(tag + 512*v))).toNat).toUInt64 = y + 65536*(e + 8*(tag + 512*v)) from UInt64.ofNat_toNat]
  refine ⟨?_,?_,?_,?_⟩ <;> apply UInt64.toNat_inj.mp
  · rw [UInt64.toNat_mod, h]; change _ % 65536 = _; omega
  · rw [UInt64.toNat_mod, UInt64.toNat_div, h]; change _ / 65536 % 8 = _; omega
  · rw [UInt64.toNat_div, h]; change _ / 268435456 = _; omega
  · rw [UInt64.toNat_mod, UInt64.toNat_div, h]; change _ / 524288 % 512 = _; omega
end

theorem top_pop {st : Array Nat} {a : Nat} {l : List Nat} (h : st.toList.reverse = a :: l) :
    (st.size == 0) = false ∧ at64 st (st.size-1) = a.toUInt64 ∧ st.pop.toList.reverse = l := by
  have e : st = l.reverse.toArray.push a := by
    apply Array.ext'
    have := congrArg List.reverse h
    simpa using this
  subst e
  refine ⟨by simp,?_,by simp⟩
  unfold at64
  simp

/-! ### The table of least sums -/
theorem size_tab (f : Nat → UInt8) (n : Nat) (o : ByteArray) : (tabulate f n o).size = o.size + n := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => rw [tabulate, ih, ByteArray.size_push]; omega

theorem look_push (o : ByteArray) (a : UInt8) (p : Nat) :
    look (o.push a) p = if p = o.size then a else look o p := by
  have z := ByteArray.size_push (bs := o) (b := a)
  unfold look
  by_cases h : p < o.size
  · rw [dif_pos (by omega), dif_pos h, if_neg (by omega)]
    simp only [ByteArray.getElem_eq_getElem_data, ByteArray.push]
    exact Array.getElem_push_lt _
  · by_cases e : p = o.size
    · subst e
      rw [dif_pos (by omega), if_pos rfl]
      simp only [ByteArray.getElem_eq_getElem_data, ByteArray.push]
      exact Array.getElem_push_eq
    · rw [dif_neg (by omega), dif_neg h, if_neg e]

theorem look_tab (f : Nat → UInt8) (n : Nat) (o : ByteArray) (p : Nat) :
    look (tabulate f n o) p = if p < o.size then look o p else if p < o.size + n then f p else 0 := by
  induction n generalizing o with
  | zero =>
    rw [tabulate]
    split
    · rfl
    · rw [if_neg (by omega)]; unfold look; rw [dif_neg (by omega)]
  | succ n ih =>
    rw [tabulate, ih, ByteArray.size_push, look_push]
    by_cases h : p < o.size
    · rw [if_pos (by omega), if_neg (by omega), if_pos h]
    · by_cases e : p = o.size
      · subst e; rw [if_pos (by omega), if_pos rfl, if_neg (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg h]
        by_cases k : p < o.size + 1 + n
        · rw [if_pos k, if_pos (by omega)]
        · rw [if_neg k, if_neg (by omega)]

theorem low_le (F : Net) (base kap : Nat) (s : ByteArray) (k p v : Nat) : low F base kap s k p v ≤ 255 := by
  induction k generalizing p v with
  | zero => exact le_refl _
  | succ k ih =>
    rw [low]
    try dsimp only
    split
    · exact le_refl _
    · split
      · omega
      · exact (Nat.min_le_right _ _).trans (ih _ _)

theorem need_eq {F : Net} {base kap rows : Nat} {s : ByteArray} {y c : Nat} (hy : y < rows) (hc : c < 8) :
    (byte (needOf F base kap rows s) (8*y+c)).toNat = low F base kap s c (7*y) 0 := by
  rw [byte_eq, needOf, look_tab]
  have z : (ByteArray.emptyWithCapacity (8*rows)).size = 0 := rfl
  rw [z, if_neg (by omega), if_pos (by omega), show (8*y+c)%8 = c by omega, show (8*y+c)/8 = y by omega]
  have := low_le F base kap s c (7*y) 0
  simp only [UInt8.toNat_toUInt64]
  change _ % 256 = _
  exact Nat.mod_eq_of_lt (by omega)

/-- The board `s₁` is `s` with more blocks used. -/
def Less (s s₁ : ByteArray) : Prop := ∀ j, look s₁ j = look s j ∨ look s₁ j = 0

theorem look_put_zero (s : ByteArray) (i : Nat) : look (put s i 0) i = 0 := by
  unfold look put
  by_cases h : i < s.size
  · simp only [dif_pos h]
    split
    · simp [ByteArray.set, ByteArray.getElem_eq_getElem_data]
    · rfl
  · simp only [dif_neg h]

theorem Less.put {s s₁ : ByteArray} (h : Less s s₁) (i : Nat) : Less s (put s₁ i 0) := by
  intro j
  by_cases c : i = j
  · right; subst c; exact look_put_zero _ _
  · rw [look_put_ne c]; exact h j

theorem low_dead {F : Net} {base kap : Nat} {s s₁ : ByteArray} {k pos v z : Nat} {A : Int}
    (sm : Less s s₁) (hA : A = (z:Int) + v - kap) (no : z/16 < low F base kap s k pos v) :
    ∀ e < k, ∀ A' s', taken F (base:Int) (e+1) pos A s₁ = some (A',s') → A' ≤ 0 := by
  induction k generalizing pos v A s₁ with
  | zero => intro e h; omega
  | succ k ih =>
    intro e he A' s' h
    rw [low] at no
    try dsimp only at no
    rw [taken] at h
    try dsimp only at h
    by_cases u : (look s₁ (at' F.blk pos) == 0) = true
    · rw [if_pos u] at h; exact absurd h (by simp)
    · rw [if_neg u] at h
      have eq : look s₁ (at' F.blk pos) = look s (at' F.blk pos) := by
        rcases sm (at' F.blk pos) with e|e
        · exact e
        · rw [e] at u; simp at u
      rw [eq] at u h
      rw [if_neg u] at no
      split at no
      · omega
      · next nk =>
        have n1 := lt_of_lt_of_le no (Nat.min_le_left _ _)
        have n2 := lt_of_lt_of_le no (Nat.min_le_right _ _)
        have val : A + gain (base:Int) (look s (at' F.blk pos)) =
            (z:Int) + ((v + base + 4*(look s (at' F.blk pos)).toNat : Nat):Int) - kap := by
          rw [hA]; unfold gain; push_cast; ring
        cases e with
        | zero =>
          simp only [taken] at h
          injection h with h
          injection h with h1 _
          rw [← h1, val]
          omega
        | succ e => exact ih (sm.put _) val n2 e (by omega) A' s' h

theorem taken_used {F : Net} {base : Int} {e c pos : Nat} {A : Int} {s : ByteArray} (hc : c ≤ e)
    (u : look s (at' F.blk (pos+c)) = 0) : taken F base (e+1) pos A s = none := by
  induction e generalizing c pos A s with
  | zero =>
    have : c = 0 := by omega
    subst this
    rw [Nat.add_zero] at u
    rw [taken]; try dsimp only
    rw [if_pos (by rw [u]; rfl)]
  | succ e ih =>
    rw [taken]; try dsimp only
    split
    · rfl
    · cases c with
      | zero => next h => rw [Nat.add_zero] at u; rw [u] at h; exact absurd rfl h
      | succ c =>
        refine ih (c := c) (by omega) ?_
        rw [show pos+1+c = pos+(c+1) by omega]
        by_cases d : at' F.blk pos = at' F.blk (pos+(c+1))
        · rw [d]; exact look_put_zero _ _
        · rw [look_put_ne d]; exact u
end Priced
