import PFlat

/-! The words of the loop with a memory. -/
set_option linter.all false
set_option linter.deprecated false
namespace Priced
open CoverToChains SuperpermLowerBounds Hunter PreimageChain IntervalBound

theorem mn_nat (a b : UInt64) : (mn a b).toNat = min a.toNat b.toNat := by
  unfold mn; split
  · next h => rw [Nat.min_eq_left (UInt64.le_iff_toNat_le.mp h)]
  · next h => rw [Nat.min_eq_right (by have := mt UInt64.le_iff_toNat_le.mpr h; omega)]

theorem push_nat {h j e : UInt64} (hj : j.toNat < 5) (he : e.toNat < 7) :
    (push h j e).toNat = 64*(h.toNat % 4398046511104) + 8*j.toNat + e.toNat := by
  unfold push; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega

theorem push_lt {h j e : UInt64} (hj : j.toNat < 5) (he : e.toNat < 7) : (push h j e).toNat < 281474976710656 := by
  rw [push_nat hj he]; omega

theorem dig_zero (h : Nat) : dig h 0 = h % 64 := by simp [dig]
theorem dig_one (h : Nat) : dig h 1 = h / 64 % 64 := by simp [dig]

theorem push_dig0 {h j e : UInt64} (hj : j.toNat < 5) (he : e.toNat < 7) : dig (push h j e).toNat 0 = 8*j.toNat+e.toNat := by
  rw [dig_zero, push_nat hj he]; omega

theorem push_dig {h j e : UInt64} (hj : j.toNat < 5) (he : e.toNat < 7) {k : Nat} (hk : k+1 < 8) :
    dig (push h j e).toNat (k+1) = dig h.toNat k := by
  unfold dig
  rw [pow_succ', ← Nat.div_div_eq_div_mul, push_nat hj he,
    show (64*(h.toNat % 4398046511104) + 8*j.toNat + e.toNat)/64 = h.toNat % 4398046511104 by omega,
    ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  have : k ≤ 6 := by omega
  interval_cases k <;> norm_num

theorem tag_nat (h : UInt64) : (tagOf h).toNat = 35*(dig h.toNat 1 % 8) + 7*(dig h.toNat 0 / 8) + dig h.toNat 0 % 8 := by
  rw [dig_zero, dig_one, show h.toNat/64%64%8 = h.toNat/64%8 by omega, show h.toNat%64/8 = h.toNat/8%8 by omega,
    show h.toNat%64%8 = h.toNat%8 by omega]
  unfold tagOf; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]
  have a := Nat.mod_lt (h.toNat/64) (show 0 < 8 by omega)
  have b := Nat.mod_lt (h.toNat/8) (show 0 < 8 by omega)
  have c := Nat.mod_lt h.toNat (show 0 < 8 by omega)
  generalize h.toNat/64%8 = a at *
  generalize h.toNat/8%8 = b at *
  generalize h.toNat%8 = c at *
  omega

theorem wordM_nat (w : UInt64) : (wordM w).toNat = w.toNat / 281474976710656 % 8 + 1 := by unfold wordM; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega
theorem wordZ_nat (w : UInt64) : (wordZ w).toNat = w.toNat / 2251799813685248 := by unfold wordZ; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]

theorem mk_word {z m h : UInt64} (hz : z.toNat < 4096) (h1 : 1 ≤ m.toNat) (h8 : m.toNat ≤ 8) (hh : h.toNat < 281474976710656) :
    (wordZ (mkWord z m h)).toNat = z.toNat ∧ (wordM (mkWord z m h)).toNat = m.toNat ∧
      (mkWord z m h).toNat % 281474976710656 = h.toNat := by
  rw [wordZ_nat, wordM_nat]
  have : (mkWord z m h).toNat = h.toNat + 281474976710656*((m.toNat-1) + 8*z.toNat) := by unfold mkWord; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega
  rw [this]; omega

theorem fr_a {h j e : UInt64} (hh : h.toNat < 281474976710656) (hj : j.toNat < 5) (he : e.toNat < 7) :
    aH (frA h j e).toUInt64 = h ∧ aJ (frA h j e).toUInt64 = j ∧ aE (frA h j e).toUInt64 = e := by
  have : (h + 281474976710656*(j + 8*e)).toNat = h.toNat + 281474976710656*(j.toNat + 8*e.toNat) := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega
  unfold frA aH aJ aE
  rw [u64_nat]
  refine ⟨?_,?_,?_⟩ <;> apply UInt64.toNat_inj.mp <;>
    simp only [UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, this] <;> omega

theorem fr_b {x v z sl low : UInt64} (hx : x.toNat < 65536) (hv : v.toNat < 8192) (hz : z.toNat < 4096) (hs : sl.toNat < 4096)
    (hl : low.toNat ≤ 256) : bX (frB x v z sl low).toUInt64 = x ∧ bV (frB x v z sl low).toUInt64 = v ∧
      bZ (frB x v z sl low).toUInt64 = z ∧ bS (frB x v z sl low).toUInt64 = sl ∧ bL (frB x v z sl low).toUInt64 = low := by
  have : (x + 65536*(v + 8192*(z + 4096*(sl + 4096*low)))).toNat =
      x.toNat + 65536*(v.toNat + 8192*(z.toNat + 4096*(sl.toNat + 4096*low.toNat))) := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega
  unfold frB bX bV bZ bS bL
  rw [u64_nat]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply UInt64.toNat_inj.mp <;>
    simp only [UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, this] <;> omega

/-- What the comparison of a stored word says. -/
theorem covers_ok {w z h d : UInt64} (c : covers w z h d = true) : z.toNat ≤ (wordZ w).toNat ∧ (wordM w).toNat ≤ d.toNat ∧
    1 ≤ (wordM w).toNat ∧ (wordM w).toNat ≤ 8 ∧
    (w.toNat % 281474976710656) % 2^(6*(wordM w).toNat-3) = h.toNat % 2^(6*(wordM w).toNat-3) := by
  unfold covers at c
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c
  obtain ⟨⟨a,b⟩,c⟩ := c
  have r := wordM_nat w
  generalize wordM w = m at *
  have r1 : 1 ≤ m.toNat ∧ m.toNat ≤ 8 := by omega
  refine ⟨UInt64.le_iff_toNat_le.mp a,UInt64.le_iff_toNat_le.mp c,r1.1,r1.2,?_⟩
  have b := congrArg UInt64.toNat b
  have sh : (67 - 6*m).toNat = 67 - 6*m.toNat := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_xor, sh, Nat.mod_eq_of_lt (by omega : 67-6*m.toNat < 64), Nat.shiftLeft_eq] at b
  have dv : 2^(6*m.toNat-3) ∣ w.toNat ^^^ h.toNat := by
    have : 2^64 ∣ (w.toNat ^^^ h.toNat) * 2^(67-6*m.toNat) := Nat.dvd_of_mod_eq_zero b
    rw [show 64 = (6*m.toNat-3) + (67-6*m.toNat) by omega, pow_add] at this
    exact Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos _) this
  rw [Nat.mod_mod_of_dvd _ (show 2^(6*m.toNat-3) ∣ 281474976710656 from
    (pow_dvd_pow 2 (by omega : 6*m.toNat-3 ≤ 48)).trans (by norm_num))]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 6*m.toNat-3
  · have t : (w.toNat ^^^ h.toNat).testBit i = false := by
      obtain ⟨q,hq⟩ := dv
      rw [hq, Nat.testBit_two_pow_mul]
      simp; omega
    rw [Nat.testBit_xor] at t
    simp only [hi, decide_true, Bool.true_and]
    revert t; cases w.toNat.testBit i <;> cases h.toNat.testBit i <;> simp
  · simp [hi]

/-- The next rows. -/
theorem nxt_ok {F : Net} {S : Quick} {n : Nat} (Q : QFacts F S n) {x j : UInt64} (hx : x.toNat < n) (hj : j.toNat < 5) :
    (nxtQ S x j).toNat = at' F.suc (5*x.toNat+j.toNat) := by
  have sm := Q.small
  have fin : ∀ (a : UInt64), a.toNat < 65536 → (a &&& 65535).toNat = a.toNat := by
    intro a ha
    rw [UInt64.toNat_and, show (65535:UInt64).toNat = 2^16-1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt ha
  have s2 := Q.suc _ hx 2 (by omega)
  have s4 := Q.suc _ hx 4 (by omega)
  rw [← Q.n2 _ hx] at s2
  rw [← Q.n4 _ hx] at s4
  have key : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
    have : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 := by omega
    rcases this with h|h|h|h|h
    · exact Or.inl (UInt64.toNat_inj.mp h)
    · exact Or.inr (Or.inl (UInt64.toNat_inj.mp h))
    · exact Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt64.toNat_inj.mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (UInt64.toNat_inj.mp h))))
  unfold nxtQ
  rcases key with rfl|rfl|rfl|rfl|rfl
  · rw [if_pos (by decide), show (16*0:UInt64) = 0 by decide, UInt64.shiftRight_zero]; exact Q.n0 _ hx
  · rw [if_pos (by decide)]; exact Q.n1 _ hx
  · rw [if_pos (by decide)]; exact (fin _ (by change _ < 65536; exact lt_of_lt_of_le s2 sm)).trans (Q.n2 _ hx)
  · rw [if_neg (by decide), show (16*(3-3):UInt64) = 0 by decide, UInt64.shiftRight_zero]; exact Q.n3 _ hx
  · rw [if_neg (by decide)]; exact (fin _ (by change _ < 65536; exact lt_of_lt_of_le s4 sm)).trans (Q.n4 _ hx)

theorem look_put {s : ByteArray} {i j : Nat} {t : UInt8} : look (put s i t) j = if i = j ∧ i < s.size then t else look s j := by
  by_cases c : i = j
  · subst c
    by_cases h : i < s.size
    · rw [if_pos ⟨rfl,h⟩]; exact look_put_same h t
    · rw [if_neg (by tauto)]; unfold put; rw [dif_neg h]
  · rw [if_neg (by tauto)]; exact look_put_ne c

theorem look_out {s : ByteArray} {i : Nat} (h : ¬ i < s.size) : look s i = 0 := by unfold look; rw [dif_neg h]
theorem lt_of_look {s : ByteArray} {i : Nat} (h : look s i ≠ 0) : i < s.size := by
  by_contra c; exact h (look_out c)

theorem backB_ok {F : Net} {s₀ : ByteArray} {b : UInt64} (k : Nat) : ∀ (r p : Nat) (w : UInt64) (s : ByteArray), k ≤ r →
    blocks64 b r w = tab F p r → s.size = s₀.size → (backB s₀ b k r w s).size = s₀.size ∧
      ∀ c, (look (backB s₀ b k r w s) c = look s₀ c ∧ ∃ i < k, at' F.blk (p+i) = c) ∨ (look (backB s₀ b k r w s) c = look s c ∧ ∀ i < k, at' F.blk (p+i) ≠ c) := by
  induction k with
  | zero => intro r p w s _ _ hs; exact ⟨hs,fun c => Or.inr ⟨rfl,fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  | succ k ih =>
    intro r p w s hr hb hs
    obtain ⟨r,rfl⟩ : ∃ r', r = r'+1 := ⟨r-1,by omega⟩
    rw [blocks64, tab_succ] at hb
    injection hb with h1 h2
    rw [backB]
    try dsimp only
    rw [h1, show ((r+1 == 4) = (r == 3)) by simp, Nat.add_sub_cancel]
    obtain ⟨a,e⟩ := ih r (p+1) _ (put s (at' F.blk p) (look s₀ (at' F.blk p))) (by omega) h2 (by rw [size_put]; exact hs)
    refine ⟨a,fun c => ?_⟩
    rcases e c with ⟨e,i,hi,f⟩ | ⟨e,f⟩
    · exact Or.inl ⟨e,i+1,by omega,by rw [← f]; congr 1; omega⟩
    · rw [e, look_put]
      by_cases q : at' F.blk p = c
      · left
        subst q
        refine ⟨?_,0,by omega,rfl⟩
        by_cases z : at' F.blk p < s.size
        · rw [if_pos ⟨rfl,z⟩]
        · rw [if_neg (by tauto), look_out z, look_out (by rw [← hs]; exact z)]
      · right
        rw [if_neg (by tauto)]
        refine ⟨rfl,fun i hi => ?_⟩
        cases i with
        | zero => exact q
        | succ i => have := f i (by omega); rwa [show p+1+i = p+(i+1) by omega] at this

theorem backQ_ok {F : Net} {S : Quick} {n : Nat} (Q : QFacts F S n) {s₀ s : ByteArray} {y e : UInt64} (hy : y.toNat < n)
    (he : e.toNat ≤ 7) (hs : s.size = s₀.size) : (backQ S s₀ y e s).size = s₀.size ∧
      ∀ c, (look (backQ S s₀ y e s) c = look s₀ c ∧ ∃ i < e.toNat, at' F.blk (7*y.toNat+i) = c) ∨ (look (backQ S s₀ y e s) c = look s c ∧ ∀ i < e.toNat, at' F.blk (7*y.toNat+i) ≠ c) := by
  have w := Q.word _ hy 0 (by omega)
  rw [u64_nat] at w
  have : wordQ S y (0:Nat).toUInt64 = at64 S.recs (4*y.toNat) := by
    unfold wordQ; rw [show ((0:Nat).toUInt64) = 0 by rfl, if_pos (by decide), show (13*0:UInt64) = 0 by decide, UInt64.shiftRight_zero]
  rw [this] at w
  exact backB_ok _ 7 _ _ _ he w hs

/-- The memory. -/
def Mem (F : Net) (n : Nat) (s₀ : ByteArray) (base kap G : Int) (tb : Array Nat) : Prop :=
  ∀ x < n, ∀ i, 32*x ≤ i → i < 32*x+32 → 1 ≤ (wordZ (at64 tb i)).toNat →
    Lem F n s₀ base kap G x (wordZ (at64 tb i)).toNat (wordM (at64 tb i)).toNat ((at64 tb i).toNat % 281474976710656) ∧
      ((wordZ (at64 tb i)).toNat : Int) ≤ G

theorem at64_set (tb : Array Nat) (i j : Nat) (w : UInt64) :
    at64 (tb.setIfInBounds i w.toNat) j = at64 tb j ∨ (i = j ∧ at64 (tb.setIfInBounds i w.toNat) j = w) := by
  by_cases c : i = j
  · subst c
    by_cases h : i < tb.size
    · right; refine ⟨rfl,?_⟩
      unfold at64; rw [dif_pos (by simpa using h)]; simp
    · left; unfold at64; rw [dif_neg (by simpa using h), dif_neg h]
  · left
    unfold at64
    by_cases h : j < tb.size
    · rw [dif_pos (by simpa using h), dif_pos h, Array.getElem_setIfInBounds_ne h c]
    · rw [dif_neg (by simpa using h), dif_neg h]

theorem place_ok {x h : UInt64} (hx : x.toNat < 65536) : 32*x.toNat ≤ (place x h).toNat ∧ (place x h).toNat+1 < 32*x.toNat+32 := by
  unfold place
  generalize ((h &&& (2047:UInt64)) * (2654435769:UInt64)) >>> (7:UInt64) = q
  have : (q &&& 15).toNat < 16 := by
    rw [UInt64.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
  generalize q &&& 15 = r at *
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.toNat_sub]; omega

theorem Mem.store {F : Net} {n : Nat} {s₀ : ByteArray} {base kap G : Int} {tb : Array Nat} (M : Mem F n s₀ base kap G tb)
    {x h w : UInt64} (hx : x.toNat < 65536)
    (L : Lem F n s₀ base kap G x.toNat (wordZ w).toNat (wordM w).toNat (w.toNat % 281474976710656) ∧ ((wordZ w).toNat : Int) ≤ G) :
    Mem F n s₀ base kap G (store tb (place x h) w) := by
  have p := place_ok (h := h) hx
  have key : ∀ k, 32*x.toNat ≤ k → k < 32*x.toNat+32 → Mem F n s₀ base kap G (tb.setIfInBounds k w.toNat) := by
    intro k k1 k2 x' hx' i i1 i2 pos
    rcases at64_set tb k i w with e | ⟨e,e'⟩
    · rw [e] at pos ⊢; exact M x' hx' i i1 i2 pos
    · rw [e'] at pos ⊢
      have : x' = x.toNat := by omega
      rw [this]; exact L
  unfold Priced.store
  split
  · exact key _ p.1 (by omega)
  · exact key _ (by omega) p.2
end Priced
