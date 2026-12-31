import PricedBridge
import PComp
import TableLaw
import MoveFacts

/-! Rows of a covering word read off by the priced search, forwards and backwards. -/
namespace Priced
open CoverToChains CoverToChains.Concrete CoverToChains.Concrete.Replay
open Replay8 S8Blue.Words SuperpermLowerBounds Hunter PreimageChain IntervalBound
open W (vertexCode)

def bk : Book := book words
def bc : Book := book (words.filter fun w => w%16 == 1)

def netF : Net := netFOf bk bc
def netB : Net := netBOf bk bc

noncomputable def idx (v : Vtx 8) : Nat := index bk (vertexCode v)
noncomputable def cls (v : Vtx 8) : Nat := number bc (vertexCode v)

theorem at_map {n i : Nat} {f : Nat → Nat} (h : i < n) : at' ((Array.range n).map f) i = f i := by
  unfold at'
  rw [dif_pos (by simpa using h)]
  simp

theorem code_idx (v : Vtx 8) : codeOf bk (idx v) = vertexCode v ∧ idx v < bk.words.size := by
  have name : bk.words[idx v]? = some (vertexCode v) := named nodup (vocab v)
  exact ⟨by change codeOf bk _ = _; unfold codeOf; rw [name]; rfl, (Array.getElem?_eq_some_iff.mp name).1⟩

/-- A reading direction. -/
structure Dir where
  net : Net
  ents : R → List (Vtx 8)
  first : R → Vtx 8
  last : R → Vtx 8
  link : R → R → Prop
  len_ok : ∀ x, (ents x).length = x.len
  mem_ok : ∀ x v, v ∈ ents x ↔ v ∈ x.entries
  blk_ok : ∀ x, x.len ≤ 7 → ∀ i (h : i < (ents x).length), at' net.blk (7*idx (first x)+i) = cls (ents x)[i]
  lst_ok : ∀ x, 1 ≤ x.len → x.len ≤ 7 → at' net.lst (7*idx (first x)+(x.len-1)) = idx (last x)
  suc_ok : ∀ x y, link x y → apart (last x) (first y) →
    ∃ j < 5, at' net.suc (5*idx (last x)+j) = idx (first y)
  perm : ∀ x, (ents x).Perm x.entries
  first_mem : ∀ x, 1 ≤ x.len → first x ∈ x.entries
  last_mem : ∀ x, 1 ≤ x.len → last x ∈ x.entries

noncomputable def fwd : Dir where
  net := netF
  ents := NRow.entries
  first := NRow.entry
  last := NRow.lastEntry
  link x y := edge x y = 3
  len_ok x := by simp [NRow.entries]
  mem_ok _ _ := Iff.rfl
  blk_ok x sz i h := by
    have hi : i < x.len := by simpa [NRow.entries] using h
    obtain ⟨c,l⟩ := code_idx x.entry
    unfold netF netFOf
    rw [at_map (by omega), show (7*idx x.entry+i)/7 = idx x.entry by omega, show (7*idx x.entry+i)%7 = i by omega,
      c, W.turn_ok _ (by omega)]
    simp [NRow.entries, cls]
  lst_ok x lo sz := by
    obtain ⟨c,l⟩ := code_idx x.entry
    unfold netF netFOf
    rw [at_map (by omega), show (7*idx x.entry+(x.len-1))/7 = idx x.entry by omega,
      show (7*idx x.entry+(x.len-1))%7 = x.len-1 by omega, c, W.turn_ok _ (by omega)]
    rfl
  suc_ok x y h a := by
    obtain ⟨k,hk,e⟩ := W.forward_mem h a
    obtain ⟨c,l⟩ := code_idx x.lastEntry
    refine ⟨k,hk,?_⟩
    unfold netF netFOf
    rw [at_map (by omega), show (5*idx x.lastEntry+k)/5 = idx x.lastEntry by omega,
      show (5*idx x.lastEntry+k)%5 = k by omega, c, e]
    rfl
  perm _ := List.Perm.refl _
  first_mem x h := x.entry_mem h
  last_mem x h := x.lastEntry_mem h

noncomputable def bwd : Dir where
  net := netB
  ents x := x.entries.reverse
  first := NRow.lastEntry
  last := NRow.entry
  link x y := edge y x = 3
  len_ok x := by simp [NRow.entries]
  mem_ok _ _ := List.mem_reverse
  blk_ok x sz i h := by
    have hi : i < x.len := by simpa [NRow.entries] using h
    obtain ⟨c,l⟩ := code_idx x.lastEntry
    unfold netB netBOf
    rw [at_map (by omega), show (7*idx x.lastEntry+i)/7 = idx x.lastEntry by omega,
      show (7*idx x.lastEntry+i)%7 = i by omega, c, W.turn_ok _ (by omega), W.backturn sz hi]
    simp [NRow.entries, cls]
  lst_ok x lo sz := by
    obtain ⟨c,l⟩ := code_idx x.lastEntry
    unfold netB netBOf
    rw [at_map (by omega), show (7*idx x.lastEntry+(x.len-1))/7 = idx x.lastEntry by omega,
      show (7*idx x.lastEntry+(x.len-1))%7 = x.len-1 by omega, c, W.turn_ok _ (by omega),
      W.backturn sz (by omega), Nat.sub_self]
    rfl
  suc_ok x y h a := by
    have a' : apart y.lastEntry x.entry := fun k => a k.symm
    obtain ⟨k,hk,e⟩ := W.backward_mem h a'
    obtain ⟨c,l⟩ := code_idx x.entry
    refine ⟨k,hk,?_⟩
    unfold netB netBOf
    rw [at_map (by omega), show (5*idx x.entry+k)/5 = idx x.entry by omega,
      show (5*idx x.entry+k)%5 = k by omega, c, e]
    rfl
  perm _ := List.reverse_perm _
  first_mem x h := x.lastEntry_mem h
  last_mem x h := x.entry_mem h

theorem cls_ne {v w : Vtx 8} (dis : apart v w) (lt : cls v < 5040) : cls v ≠ cls w :=
  different dis lt

/-- `s` agrees with `s₀` on every free block that is not a rotation of a member of `O`. -/
def Rep (s₀ s : ByteArray) (O : Vtx 8 → Prop) : Prop :=
  ∀ v, look s₀ (cls v) ≠ 0 → (∀ o, O o → apart o v) → look s (cls v) = look s₀ (cls v)

/-- Gain of a block: 0 if it is marked used from the start. -/
noncomputable def worthOf (base : Int) (s₀ : ByteArray) (v : Vtx 8) : Int :=
  if look s₀ (cls v) = 0 then 0 else gain base (look s₀ (cls v))

theorem taken_ok {S : Net} {base : Int} {s₀ : ByteArray} (size : s₀.size = 5040)
    (vs : List (Vtx 8)) {pos : Nat} {v : Int} {s : ByteArray} {O : Vtx 8 → Prop}
    (tab : ∀ i (h : i < vs.length), at' S.blk (pos+i) = cls vs[i])
    (rep : Rep s₀ s O) (free : ∀ a ∈ vs, look s₀ (cls a) ≠ 0)
    (ap : ∀ a ∈ vs, ∀ o, O o → apart o a) (pw : vs.Pairwise apart) :
    ∃ s', taken S base vs.length pos v s = some (v + (vs.map (worthOf base s₀)).sum, s') ∧
      Rep s₀ s' (fun o => o ∈ vs ∨ O o) := by
  induction vs generalizing pos v s O with
  | nil => exact ⟨s, by simp [taken], by simpa using rep⟩
  | cons a t ih =>
    have ha := free a (by simp)
    have h0 : at' S.blk pos = cls a := tab 0 (by simp)
    have hs : look s (cls a) = look s₀ (cls a) := rep a ha (ap a (by simp))
    rw [List.pairwise_cons] at pw
    have lt : ∀ b, look s₀ (cls b) ≠ 0 → cls b < 5040 := by
      intro b hb
      by_contra bad
      exact hb (by unfold look; rw [dif_neg (by omega)])
    have rep' : Rep s₀ (put s (cls a) 0) (fun o => o = a ∨ O o) := by
      intro b hb hO
      have d : apart a b := hO a (Or.inl rfl)
      rw [look_put_ne (fun e => cls_ne d (lt a ha) e)]
      exact rep b hb (fun o ho => hO o (Or.inr ho))
    obtain ⟨s',e,r⟩ := ih (pos := pos+1) (v := v + gain base (look s₀ (cls a)))
      (s := put s (cls a) 0) (O := fun o => o = a ∨ O o)
      (by intro i h; have := tab (i+1) (by simpa using h); simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
      rep' (fun b hb => free b (by simp [hb]))
      (by
        rintro b hb o (rfl|ho)
        · exact pw.1 b hb
        · exact ap b (by simp [hb]) o ho) pw.2
    refine ⟨s',?_,?_⟩
    · rw [List.length_cons, taken]
      simp only [h0, hs]
      rw [if_neg (by simpa using ha), e]
      simp only [List.map_cons, List.sum_cons, worthOf, if_neg ha]
      rw [Int.add_assoc]
    · intro b hb hO
      apply r b hb
      rintro o (ho|rfl|ho)
      · exact hO o (Or.inl (by simp [ho]))
      · exact hO _ (Or.inl (by simp))
      · exact hO o (Or.inr ho)

end Priced
