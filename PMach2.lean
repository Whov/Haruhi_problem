import PMach

/-! The main loop. -/
set_option linter.all false
set_option linter.deprecated false
namespace Priced
open CoverToChains SuperpermLowerBounds Hunter PreimageChain IntervalBound

/-- All continuations of a state for `m` more rows stay at or below `G`. -/
def GoodSt (F : Net) (base kap G : Int) : Nat → Nat → Int → ByteArray → Prop
  | 0,_,_,_ => True
  | m+1,x,z,s => ∀ j < 5, ∀ k < 7, ∀ A' s', taken F base (k+1) (7*at' F.suc (5*x+j)) (z-kap) s = some (A',s') → 0 < A' →
      A' ≤ G ∧ GoodSt F base kap G m (at' F.lst (7*at' F.suc (5*x+j)+k)) A' s'

/-- The same for a row of which `e` blocks are taken. -/
def RowFrom (F : Net) (base kap G : Int) (m y e : Nat) (A : Int) (s : ByteArray) : Prop :=
  ∀ k, e+k < 7 → ∀ A' s', taken F base (k+1) (7*y+e) A s = some (A',s') → 0 < A' →
    A' ≤ G ∧ GoodSt F base kap G m (at' F.lst (7*y+(e+k))) A' s'

structure QFacts (F : Net) (S : Quick) (n : Nat) : Prop where
  pos : 0 < n
  small : n ≤ 65536
  blk : ∀ y < n, ∀ e < 7, (blockQ S y.toUInt64 e.toUInt64).toNat = at' F.blk (7*y+e)
  lst : ∀ y < n, ∀ e < 7, (lastQ S y.toUInt64 e.toUInt64).toNat = at' F.lst (7*y+e)
  lt : ∀ y < n, ∀ e < 7, at' F.lst (7*y+e) < n
  word : ∀ y < n, ∀ e < 8, blocks64 (at64 S.recs (4*y+1)) (7-e) (wordQ S y.toUInt64 e.toUInt64) = tab F (7*y+e) (7-e)
  n0 : ∀ y < n, (at64 S.nxt (2*y) &&& 65535).toNat = at' F.suc (5*y)
  n1 : ∀ y < n, ((at64 S.nxt (2*y) >>> 16) &&& 65535).toNat = at' F.suc (5*y+1)
  n2 : ∀ y < n, (at64 S.nxt (2*y) >>> 32).toNat = at' F.suc (5*y+2)
  n3 : ∀ y < n, (at64 S.nxt (2*y+1) &&& 65535).toNat = at' F.suc (5*y+3)
  n4 : ∀ y < n, (at64 S.nxt (2*y+1) >>> 16).toNat = at' F.suc (5*y+4)
  cap : ∀ y < n, capOK F S y = true
  suc : ∀ y < n, ∀ j < 5, at' F.suc (5*y+j) < n

theorem quick_facts {F : Net} {S : Quick} {n : Nat} (h : quickOK F S n = true) : QFacts F S n := by
  unfold quickOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, rowOK, beq_iff_eq] at h
  obtain ⟨⟨a,b⟩,h⟩ := h
  exact {
    pos := a
    small := b
    blk := fun y hy e he => ((h y hy).1.1.1.1 e he).1.1
    lst := fun y hy e he => ((h y hy).1.1.1.1 e he).1.2
    lt := fun y hy e he => ((h y hy).1.1.1.1 e he).2
    word := fun y hy e he => (h y hy).1.1.1.2 e he
    n0 := fun y hy => (h y hy).1.1.2.1.1.1.1
    n1 := fun y hy => (h y hy).1.1.2.1.1.1.2
    n2 := fun y hy => (h y hy).1.1.2.1.1.2
    n3 := fun y hy => (h y hy).1.1.2.1.2
    n4 := fun y hy => (h y hy).1.1.2.2
    cap := fun y hy => (h y hy).1.2
    suc := fun y hy j hj => (h y hy).2 j hj }

section
variable (F : Net) (S : Quick) (n : Nat) (s₀ : ByteArray) (base kap top : UInt64)

/-- What the tag of a row says about the row before. -/
def Tag (y tag : UInt64) (s : ByteArray) : Prop :=
  tag.toNat = 245 ∨ ∃ p < n, ∃ i < 7, ∃ j < 5, tag.toNat = 35*i+7*j ∧ y.toNat = at' F.suc (5*at' F.lst (7*p+i)+j) ∧
    ∀ k ≤ i, look s (at' F.blk (7*p+k)) = 0

structure RInv (y e v tag : UInt64) (s : ByteArray) : Prop where
  hy : y.toNat < n
  he : e.toNat ≤ 7
  hv : v.toNat ≤ top.toNat
  ht : Tag F n y tag s
  row : ∀ i < e.toNat, look s (at' F.blk (7*y.toNat+i)) = 0
  less : Less s₀ s

def SInv : List Nat → ByteArray → Prop
  | [],_ => True
  | a::l,s => RInv F n s₀ top (itemY a.toUInt64) (itemE a.toUInt64) (itemV a.toUInt64) (itemT a.toUInt64) s ∧
      SInv l (back S s₀ (itemY a.toUInt64) (itemE a.toUInt64).toNat s)

def SGood : List Nat → ByteArray → Prop
  | [],_ => True
  | a::l,s => (∀ m, RowFrom F base.toNat kap.toNat (top.toNat-kap.toNat) m (itemY a.toUInt64).toNat (itemE a.toUInt64).toNat
        ((itemV a.toUInt64).toNat - kap.toNat) s) ∧
      SGood l (back S s₀ (itemY a.toUInt64) (itemE a.toUInt64).toNat s)
end

theorem look_put_same {s : ByteArray} {i : Nat} (h : i < s.size) (t : UInt8) : look (put s i t) i = t := by
  have z : i < (put s i t).size := by rw [size_put]; exact h
  unfold look
  rw [dif_pos z]
  simp only [put, dif_pos h, ByteArray.set, ByteArray.getElem_eq_getElem_data]
  exact Array.getElem_set_self _

theorem Less.back {S : Quick} {s₀ s : ByteArray} (h : Less s₀ s) (y : UInt64) (k : Nat) : Less s₀ (back S s₀ y k s) := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rw [Priced.back]
    refine ih ?_
    intro j
    by_cases c : (blockQ S y k.toUInt64).toNat = j
    · subst c
      by_cases b : (blockQ S y k.toUInt64).toNat < s.size
      · left
        exact look_put_same b _
      · right
        unfold look Priced.put
        simp only [dif_neg b]
    · rw [look_put_ne c]; exact h j

theorem Tag.bound {F : Net} {n : Nat} {y tag : UInt64} {s : ByteArray} (h : Tag F n y tag s) :
    tag.toNat ≤ 245 ∧ tag.toNat % 7 = 0 := by
  rcases h with h | ⟨p,_,i,hi,j,hj,h,_⟩ <;> omega

theorem zero_put {s : ByteArray} {i j : Nat} (h : look s j = 0) : look (put s i 0) j = 0 := by
  by_cases c : i = j
  · subst c; exact look_put_zero _ _
  · rw [look_put_ne c]; exact h

theorem Tag.put {F : Net} {n : Nat} {y tag : UInt64} {s : ByteArray} (h : Tag F n y tag s) (i : Nat) :
    Tag F n y tag (put s i 0) := by
  rcases h with h | ⟨p,hp,k,hk,j,hj,a,b,c⟩
  · exact Or.inl h
  · exact Or.inr ⟨p,hp,k,hk,j,hj,a,b,fun q hq => zero_put (c q hq)⟩

theorem cap_after {F : Net} {S : Quick} {U : List Nat} {t x : Nat} {s : ByteArray} (h : capAfter F S U t x = true)
    (z : ∀ b ∈ U, look s b = 0) : ∀ j < 5, (capQ S t.toUInt64 j.toUInt64).toNat = 7 ∨
      look s (at' F.blk (7*at' F.suc (5*x+j) + (capQ S t.toUInt64 j.toUInt64).toNat)) = 0 := by
  intro j hj
  unfold capAfter at h
  have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
  rcases this with h | h
  · exact Or.inl h
  · exact Or.inr (z _ h)

/-- After a state is reached, the table tells how many blocks of the next rows can be free. -/
theorem cap_state {F : Net} {S : Quick} {n : Nat} (Q : QFacts F S n) {y tag : UInt64} {s : ByteArray} (hy : y.toNat < n)
    (ht : Tag F n y tag s) {e : Nat} (he : e < 7) (row : ∀ i ≤ e, look s (at' F.blk (7*y.toNat+i)) = 0) :
    ∀ j < 5, (capQ S (tag.toNat+e).toUInt64 j.toUInt64).toNat = 7 ∨
      look s (at' F.blk (7*at' F.suc (5*at' F.lst (7*y.toNat+e)+j) + (capQ S (tag.toNat+e).toUInt64 j.toUInt64).toNat)) = 0 := by
  rcases ht with h | ⟨p,hp,k,hk,j,hj,a,b,c⟩
  · rw [h]
    have := List.all_eq_true.mp (Q.cap _ hy) e (List.mem_range.mpr he)
    refine cap_after (Bool.and_eq_true_iff.mp this).1 ?_
    intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact row i (by have := List.mem_range.mp hi; omega)
  · rw [a]
    have := List.all_eq_true.mp (Q.cap _ hp) k (List.mem_range.mpr hk)
    have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp this).2 j (List.mem_range.mpr hj)
    have := List.all_eq_true.mp this e (List.mem_range.mpr he)
    rw [← b] at this
    refine cap_after this ?_
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      exact row i (by have := List.mem_range.mp hi; omega)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      exact c i (by have := List.mem_range.mp hi; omega)

theorem item_out' {n : Nat} {y e v tag top : UInt64} (hn : n ≤ 65536) (htop : top.toNat < 2^30)
    (hy : y.toNat < n) (he : e.toNat ≤ 7) (hv : v.toNat ≤ top.toNat) (ht : tag.toNat ≤ 245) :
    itemY (item y e v tag).toUInt64 = y ∧ itemE (item y e v tag).toUInt64 = e ∧
    itemV (item y e v tag).toUInt64 = v ∧ itemT (item y e v tag).toUInt64 = tag :=
  item_out (by omega) (by omega) (by omega) (by omega)

/-- One more row on the stack, or a reason to leave it out. -/
theorem addRow_ok {F : Net} {S : Quick} {n : Nat} (Q : QFacts F S n) {s₀ s : ByteArray} {base kap top z y c tag : UInt64}
    (htop : top.toNat < 2^30) (hc : c.toNat < 8) (hz : z.toNat ≤ top.toNat) (hy : y.toNat < n) (less : Less s₀ s)
    (ht : Tag F n y tag s) (cp : c.toNat = 7 ∨ look s (at' F.blk (7*y.toNat+c.toNat)) = 0) {st : Array Nat}
    (inv : SInv F S n s₀ top st.toList.reverse s) :
    SInv F S n s₀ top (addRow (needOf F base.toNat kap.toNat n s₀) z y c tag st).toList.reverse s ∧
    (SGood F S s₀ base kap top (addRow (needOf F base.toNat kap.toNat n s₀) z y c tag st).toList.reverse s →
      (∀ m, RowFrom F base.toNat kap.toNat (top.toNat-kap.toNat) m y.toNat 0 (z.toNat - kap.toNat) s) ∧
      SGood F S s₀ base kap top st.toList.reverse s) := by
  unfold addRow
  by_cases h : z / 16 < byte (needOf F base.toNat kap.toNat n s₀) (8*y+c).toNat
  · rw [if_pos h]
    refine ⟨inv,fun g => ⟨?_,g⟩⟩
    have small := Q.small
    have e1 : (8*y+c).toNat = 8*y.toNat+c.toNat := by
      have a : (8*y).toNat = 8*y.toNat := by
        rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by change 8*y.toNat < _; omega)
      rw [UInt64.toNat_add, a]; exact Nat.mod_eq_of_lt (by omega)
    rw [e1] at h
    have h' := UInt64.lt_iff_toNat_lt.mp h
    rw [need_eq hy hc, UInt64.toNat_div] at h'
    change z.toNat / 16 < _ at h'
    intro m k hk A' s' tk pos
    change taken F (base.toNat:Int) (k+1) (7*y.toNat) ((z.toNat:Int) - kap.toNat) s = _ at tk
    by_cases kc : k < c.toNat
    · have := low_dead (s₁ := s) (A := (z.toNat:Int) - kap.toNat) less (by push_cast; ring) h' k kc A' s' tk
      omega
    · rcases cp with cp | cp
      · omega
      · have := taken_used (F := F) (base := (base.toNat:Int)) (A := (z.toNat:Int) - kap.toNat) (e := k) (by omega : c.toNat ≤ k) cp
        rw [this] at tk
        exact absurd tk (by simp)
  · rw [if_neg h]
    obtain ⟨a,b,c,d⟩ := item_out' (y := y) (e := 0) (v := z) Q.small htop hy (by decide) hz ht.bound.1
    have l : (st.push (item y 0 z tag)).toList.reverse = item y 0 z tag :: st.toList.reverse := by simp
    rw [l]
    rw [SInv, SGood, a, b, c, d]
    refine ⟨⟨⟨hy,by decide,hz,ht,fun i hi => absurd hi (Nat.not_lt_zero _),less⟩,inv⟩,fun g => ⟨g.1,g.2⟩⟩

theorem word_step {F : Net} {S : Quick} {y e w : UInt64} {pos : Nat} (he : e.toNat < 7)
    (h : blocks64 (at64 S.recs (4*y.toNat+1)) (7-e.toNat) w = tab F pos (7-e.toNat)) :
    (w &&& 8191).toNat = at' F.blk pos ∧
    blocks64 (at64 S.recs (4*y.toNat+1)) (7-(e.toNat+1)) (if e == 3 then at64 S.recs (4*y.toNat+1) else w >>> 13)
      = tab F (pos+1) (7-(e.toNat+1)) := by
  obtain ⟨k,hk⟩ : ∃ k, 7 - e.toNat = k+1 := ⟨6-e.toNat, by omega⟩
  rw [hk, blocks64, tab_succ] at h
  injection h with h1 h2
  refine ⟨h1,?_⟩
  rw [show 7-(e.toNat+1) = k by omega]
  have : (e == 3) = (k == 3) := by
    have a : e = 3 ↔ e.toNat = 3 := by rw [← UInt64.toNat_inj]; rfl
    by_cases c : e = 3
    · have := a.mp c
      rw [show k = 3 by omega, c]; rfl
    · have := mt a.mpr c
      rw [beq_eq_false_iff_ne.mpr c, beq_eq_false_iff_ne.mpr (by omega : k ≠ 3)]
  rw [this]
  exact h2

theorem and7 (x : UInt64) : (x &&& 7).toNat < 8 := by
  rw [UInt64.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_right (by decide)

theorem u64_nat (x : UInt64) : x.toNat.toUInt64 = x := UInt64.ofNat_toNat

theorem mach_ok {F : Net} {S : Quick} {n : Nat} (Q : QFacts F S n) {s₀ : ByteArray} {base kap top : UInt64}
    (hb : base.toNat ≤ 1000) (htop : top.toNat < 2^30) (hk : kap.toNat ≤ top.toNat)
    (fuel : Nat) : ∀ (st : Array Nat) (y e v tag w : UInt64) (s : ByteArray), RInv F n s₀ top y e v tag s →
      blocks64 (at64 S.recs (4*y.toNat+1)) (7-e.toNat) w = tab F (7*y.toNat+e.toNat) (7-e.toNat) →
      SInv F S n s₀ top st.toList.reverse (back S s₀ y e.toNat s) →
      bad (mach S (needOf F base.toNat kap.toNat n s₀) s₀ base kap top fuel st y e v tag w s) = false →
      (∀ m, RowFrom F base.toNat kap.toNat (top.toNat-kap.toNat) m y.toNat e.toNat (v.toNat - kap.toNat) s) ∧
      SGood F S s₀ base kap top st.toList.reverse (back S s₀ y e.toNat s) := by
  induction fuel with
  | zero => intro st y e v tag w s _ _ _ h; simp [mach, bad] at h
  | succ fuel ih =>
    -- going on with the top of the stack
    have resume : ∀ (st : Array Nat) (s : ByteArray), SInv F S n s₀ top st.toList.reverse s →
        bad (if st.size == 0 then s else
          let u := at64 st (st.size-1)
          mach S (needOf F base.toNat kap.toNat n s₀) s₀ base kap top fuel st.pop (itemY u) (itemE u) (itemV u) (itemT u)
            (wordQ S (itemY u) (itemE u)) s) = false → SGood F S s₀ base kap top st.toList.reverse s := by
      intro st s inv ok
      cases l : st.toList.reverse with
      | nil => trivial
      | cons a t =>
        obtain ⟨p1,p2,p3⟩ := top_pop l
        rw [l, SInv] at inv
        rw [p1] at ok
        try dsimp only at ok
        rw [if_neg (by simp), p2] at ok
        rw [SGood]
        have wd := Q.word _ inv.1.hy (itemE a.toUInt64).toNat (by have := inv.1.he; omega)
        rw [u64_nat, u64_nat] at wd
        have := ih st.pop _ _ _ _ _ s inv.1 wd (by rw [p3]; exact inv.2) ok
        rw [p3] at this
        exact this
    intro st y e v tag w s ri wd inv ok
    have hy := ri.hy
    have he := ri.he
    have hv := ri.hv
    have small := Q.small
    rw [mach] at ok
    try dsimp only at ok
    by_cases t0 : (if (e == 7) = true then 0 else look64 s (w &&& 8191)) == 0
    · rw [if_pos t0] at ok
      refine ⟨?_, resume st _ inv ok⟩
      intro m k hk7 A' s' tk pos
      exfalso
      have e7 : e.toNat < 7 := by omega
      have ne : (e == 7) = false := by
        rw [beq_eq_false_iff_ne]; intro c; rw [c] at e7; exact absurd e7 (by decide)
      rw [ne, if_neg (by simp), look64_eq, zero64, (word_step e7 wd).1] at t0
      have z : look s (at' F.blk (7*y.toNat+e.toNat+0)) = 0 := by simpa using t0
      rw [taken_used (Nat.zero_le k) z] at tk
      exact absurd tk (by simp)
    · rw [if_neg t0] at ok
      have ne : (e == 7) = false := by
        by_contra c
        rw [Bool.not_eq_false] at c
        rw [if_pos c] at t0; exact t0 rfl
      have e7 : e.toNat < 7 := by
        have c := beq_eq_false_iff_ne.mp ne
        have : e.toNat ≠ 7 := fun h => c (UInt64.toNat_inj.mp h)
        omega
      obtain ⟨w1,w2⟩ := word_step e7 wd
      rw [ne, if_neg (by simp), look64_eq, zero64, w1] at t0
      rw [ne] at ok
      simp only [Bool.false_eq_true, if_false, look64_eq, w1] at ok
      generalize hc : at' F.blk (7*y.toNat+e.toNat) = c at *
      have ht := UInt8.toNat_lt (look s c)
      have ad := add64 (t := look s c) hb (v := v) (by omega)
      have val : (v.toNat:Int) - kap.toNat + gain (base.toNat:Int) (look s c) =
          ((v + base + 4 * (look s c).toUInt64).toNat : Int) - kap.toNat := by
        rw [ad]; unfold gain; push_cast; ring
      generalize hu : v + base + 4 * (look s c).toUInt64 = u at *
      have e1 : (e+1).toNat = e.toNat+1 := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by change e.toNat+1 < _; omega)
      have less' : Less s₀ (put s c 0) := ri.less.put c
      have bk : back S s₀ y (e+1).toNat (put s c 0) = back S s₀ y e.toNat s := by
        have q := Q.blk _ hy _ e7
        rw [u64_nat, hc] at q
        rw [e1, back]
        try dsimp only
        rw [q]
        congr 1
        rcases ri.less c with h | h
        · rw [← h]; exact put_back s c 0
        · exact absurd (by rw [h]; rfl) t0
      have row' : ∀ i ≤ e.toNat, look (put s c 0) (at' F.blk (7*y.toNat+i)) = 0 := by
        intro i hi
        by_cases q : i = e.toNat
        · rw [q, hc]; exact look_put_zero _ _
        · exact zero_put (ri.row i (by omega))
      have wd' : blocks64 (at64 S.recs (4*y.toNat+1)) (7-(e+1).toNat) (if (e == 3) = true then at64 S.recs (4*y.toNat+1) else w >>> 13)
          = tab F (7*y.toNat+(e+1).toNat) (7-(e+1).toNat) := by
        rw [e1]; exact w2
      -- one more block
      have step : ∀ m, (0 < (u.toNat:Int) - kap.toNat → u.toNat ≤ top.toNat ∧
            GoodSt F base.toNat kap.toNat (top.toNat-kap.toNat) m (at' F.lst (7*y.toNat+e.toNat)) (u.toNat - kap.toNat) (put s c 0)) →
          RowFrom F base.toNat kap.toNat (top.toNat-kap.toNat) m y.toNat (e+1).toNat (u.toNat - kap.toNat) (put s c 0) →
          RowFrom F base.toNat kap.toNat (top.toNat-kap.toNat) m y.toNat e.toNat (v.toNat - kap.toNat) s := by
        intro m h1 h2 k hk7 A' s' tk pos
        rw [taken] at tk
        try dsimp only at tk
        rw [hc, if_neg t0, val] at tk
        cases k with
        | zero =>
          simp only [taken] at tk
          injection tk with tk
          injection tk with t1 t2
          subst t1; subst t2
          obtain ⟨g1,g2⟩ := h1 pos
          exact ⟨by omega,by simpa using g2⟩
        | succ k =>
          have := h2 k (by omega) A' s' (by rw [e1]; exact tk) pos
          rw [e1] at this
          rwa [show e.toNat+(k+1) = e.toNat+1+k by omega]
      by_cases low : u ≤ kap
      · rw [if_pos low] at ok
        have low' := UInt64.le_iff_toNat_le.mp low
        have := ih st y (e+1) u tag _ (put s c 0)
          ⟨hy,by omega,by omega,ri.ht.put c,fun i hi => row' i (by omega),less'⟩ wd' (by rw [bk]; exact inv) ok
        rw [bk] at this
        exact ⟨fun m => step m (fun h => by omega) (this.1 m), this.2⟩
      · rw [if_neg low] at ok
        by_cases hi : top < u
        · rw [if_pos hi] at ok; simp [bad] at ok
        · rw [if_neg hi] at ok
          have low' : ¬ u.toNat ≤ kap.toNat := fun h => low (UInt64.le_iff_toNat_le.mpr h)
          have hi' : ¬ top.toNat < u.toNat := fun h => hi (UInt64.lt_iff_toNat_lt.mpr h)
          have sub : (u - kap).toNat = u.toNat - kap.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
          have hz : (u-kap).toNat ≤ top.toNat := by omega
          have tb := ri.ht.bound
          have ls := Q.lst _ hy _ e7
          have xlt := Q.lt _ hy _ e7
          rw [u64_nat, u64_nat] at ls
          generalize lastQ S y e = x at *
          have te : (tag+e).toNat = tag.toNat+e.toNat := by
            rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
          have tm : (35*((tag+e)%7)).toNat = 35*e.toNat := by
            rw [UInt64.toNat_mul, UInt64.toNat_mod, te]
            change 35*((tag.toNat+e.toNat)%7) % _ = _
            rw [show (tag.toNat+e.toNat)%7 = e.toNat by omega]
            exact Nat.mod_eq_of_lt (by omega)
          have cs := cap_state Q hy (ri.ht.put c) e7 row'
          rw [← te, u64_nat, ← ls] at cs
          rw [← ls] at xlt
          -- the continuation of this row
          have i0 : SInv F S n s₀ top (st.push (item y (e+1) u tag)).toList.reverse (put s c 0) := by
            obtain ⟨a,b,c',d⟩ := item_out' (y := y) (e := e+1) (v := u) small htop hy (by omega) (by omega) tb.1
            rw [show (st.push (item y (e+1) u tag)).toList.reverse = item y (e+1) u tag :: st.toList.reverse by simp, SInv, a, b, c', d]
            exact ⟨⟨hy,by omega,by omega,ri.ht.put c,fun i hi => row' i (by omega),less'⟩,by rw [bk]; exact inv⟩
          have g0 : SGood F S s₀ base kap top (st.push (item y (e+1) u tag)).toList.reverse (put s c 0) →
              (∀ m, RowFrom F base.toNat kap.toNat (top.toNat-kap.toNat) m y.toNat (e+1).toNat (u.toNat - kap.toNat) (put s c 0)) ∧
              SGood F S s₀ base kap top st.toList.reverse (back S s₀ y e.toNat s) := by
            obtain ⟨a,b,c',d⟩ := item_out' (y := y) (e := e+1) (v := u) small htop hy (by omega) (by omega) tb.1
            rw [show (st.push (item y (e+1) u tag)).toList.reverse = item y (e+1) u tag :: st.toList.reverse by simp, SGood, a, b, c', bk]
            exact fun h => h
          unfold addRows at ok
          try dsimp only at ok
          generalize st.push (item y (e+1) u tag) = st0 at *
          -- the five next rows
          have tagj : ∀ (z r : UInt64) (j : Nat), j < 5 → r.toNat = 35*e.toNat+7*j → z.toNat = at' F.suc (5*x.toNat+j) →
              Tag F n z r (put s c 0) := by
            intro z r j hj hr hz
            exact Or.inr ⟨y.toNat,hy,e.toNat,e7,j,hj,hr,by rw [← ls]; exact hz,row'⟩
          have addk : ∀ k : UInt64, k.toNat < 100 → (35*((tag+e)%7)+k).toNat = 35*e.toNat+k.toNat := by
            intro k hk
            rw [UInt64.toNat_add, tm]; exact Nat.mod_eq_of_lt (by omega)
          have c0 := cs 0 (by omega)
          have c1 := cs 1 (by omega)
          have c2 := cs 2 (by omega)
          have c3 := cs 3 (by omega)
          have c4 := cs 4 (by omega)
          have cq : ∀ k, capQ S (tag+e) k = (at64 S.cap (tag+e).toNat >>> (3*k)) &&& 7 := fun _ => rfl
          rw [cq, show (3 * (0:Nat).toUInt64 : UInt64) = 0 by decide, UInt64.shiftRight_zero, Nat.add_zero, ← Q.n0 _ xlt] at c0
          rw [cq, show (3 * (1:Nat).toUInt64 : UInt64) = 3 by decide, ← Q.n1 _ xlt] at c1
          rw [cq, show (3 * (2:Nat).toUInt64 : UInt64) = 6 by decide, ← Q.n2 _ xlt] at c2
          rw [cq, show (3 * (3:Nat).toUInt64 : UInt64) = 9 by decide, ← Q.n3 _ xlt] at c3
          rw [cq, show (3 * (4:Nat).toUInt64 : UInt64) = 12 by decide, ← Q.n4 _ xlt] at c4
          have s0 := Q.suc _ xlt 0 (by omega)
          have s1 := Q.suc _ xlt 1 (by omega)
          have s2 := Q.suc _ xlt 2 (by omega)
          have s3 := Q.suc _ xlt 3 (by omega)
          have s4 := Q.suc _ xlt 4 (by omega)
          rw [Nat.add_zero, ← Q.n0 _ xlt] at s0
          rw [← Q.n1 _ xlt] at s1
          rw [← Q.n2 _ xlt] at s2
          rw [← Q.n3 _ xlt] at s3
          rw [← Q.n4 _ xlt] at s4
          have a0 := addRow_ok (base := base) (kap := kap) Q htop (and7 _) hz s0 less' (tagj _ _ 0 (by omega) (by omega) (Q.n0 _ xlt)) c0 i0
          have a1 := addRow_ok (base := base) (kap := kap) Q htop (and7 _) hz s1 less' (tagj _ _ 1 (by omega) (addk 7 (by decide)) (Q.n1 _ xlt)) c1 a0.1
          have a2 := addRow_ok (base := base) (kap := kap) Q htop (and7 _) hz s2 less' (tagj _ _ 2 (by omega) (addk 14 (by decide)) (Q.n2 _ xlt)) c2 a1.1
          have a3 := addRow_ok (base := base) (kap := kap) Q htop (and7 _) hz s3 less' (tagj _ _ 3 (by omega) (addk 21 (by decide)) (Q.n3 _ xlt)) c3 a2.1
          have a4 := addRow_ok (base := base) (kap := kap) Q htop (and7 _) hz s4 less' (tagj _ _ 4 (by omega) (addk 28 (by decide)) (Q.n4 _ xlt)) c4 a3.1
          obtain ⟨r4,g⟩ := a4.2 (resume _ _ a4.1 ok)
          obtain ⟨r3,g⟩ := a3.2 g
          obtain ⟨r2,g⟩ := a2.2 g
          obtain ⟨r1,g⟩ := a1.2 g
          obtain ⟨r0,g⟩ := a0.2 g
          obtain ⟨rc,g⟩ := g0 g
          refine ⟨fun m => step m (fun _ => ⟨by omega,?_⟩) (rc m), g⟩
          cases m with
          | zero => trivial
          | succ m =>
            rw [GoodSt]
            intro j hj k hk7 A' s' tk pos
            rw [← ls] at tk ⊢
            have zz : ((u-kap).toNat : Int) = u.toNat - kap.toNat := by omega
            rw [← zz] at tk
            have fin : ∀ z : UInt64, z.toNat = at' F.suc (5*x.toNat+j) →
                RowFrom F base.toNat kap.toNat (top.toNat-kap.toNat) m z.toNat 0 ((u-kap).toNat - kap.toNat) (put s c 0) →
                A' ≤ (top.toNat:Int)-kap.toNat ∧ GoodSt F base.toNat kap.toNat (top.toNat-kap.toNat) m
                  (at' F.lst (7*at' F.suc (5*x.toNat+j)+k)) A' s' := by
              intro z hz r
              have := r k (by omega) A' s' (by rw [hz]; exact tk) pos
              rwa [hz, Nat.zero_add] at this
            match j, hj with
            | 0, _ => exact fin _ (Q.n0 _ xlt) (r0 m)
            | 1, _ => exact fin _ (Q.n1 _ xlt) (r1 m)
            | 2, _ => exact fin _ (Q.n2 _ xlt) (r2 m)
            | 3, _ => exact fin _ (Q.n3 _ xlt) (r3 m)
            | 4, _ => exact fin _ (Q.n4 _ xlt) (r4 m)
end Priced
