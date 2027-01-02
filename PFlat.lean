import PFlatC
import PMach2

/-! What the loop with a memory has shown at every moment, in terms of numbers and boards. -/
set_option linter.all false
set_option linter.deprecated false
namespace Priced
open CoverToChains SuperpermLowerBounds Hunter PreimageChain IntervalBound

/-- A row of the present path: its number, the step that led to it, and its number of blocks minus 1. -/
structure Rw where
  y : Nat
  j : Nat
  e : Nat

section
variable (F : Net) (n : Nat) (s₀ : ByteArray) (base kap G : Int)

def RUsed (r : Rw) (s : ByteArray) : Prop := ∀ k ≤ r.e, look s (at' F.blk (7*r.y+k)) = 0
abbrev Rw.last (r : Rw) : Nat := at' F.lst (7*r.y+r.e)

/-- Boards on which the rows `low` to `d-1` of the path are used. -/
def Cls (R : Nat → Rw) (low d : Nat) (s : ByteArray) : Prop :=
  Less s₀ s ∧ ∀ i, low ≤ i → i < d → RUsed F (R i) s

def Good (x : Nat) (z : Int) (s : ByteArray) : Prop := ∀ m, GoodSt F base kap G m x z s
def Row0 (y : Nat) (z : Int) (s : ByteArray) : Prop := ∀ m, RowFrom F base kap G m y 0 (z-kap) s

/-- The rows before number `j` after the state are done. -/
def ClA (R : Nat → Rw) (d x : Nat) (z sl : Int) (low j : Nat) : Prop :=
  ∀ s, Cls F s₀ R low d s → ∀ z' : Int, z' ≤ z+sl → ∀ i < j, i < 5 → Row0 F base kap G (at' F.suc (5*x+i)) z' s
/-- Row `y` is done for its first `e` ends. -/
def ClB (R : Nat → Rw) (d : Nat) (z sl : Int) (low y e : Nat) : Prop :=
  ∀ s, Cls F s₀ R low d s → ∀ z' : Int, z' ≤ z+sl → ∀ k < e, ∀ A' s', taken F base (k+1) (7*y) (z'-kap) s = some (A',s') →
    0 < A' → A' ≤ G ∧ Good F base kap G (at' F.lst (7*y+k)) A' s'

/-- Sum of the gains of `k` blocks from place `p`. -/
def gs : Nat → Nat → Int
  | 0,_ => 0
  | k+1,p => gain base (look s₀ (at' F.blk p)) + gs k (p+1)

def dig (h k : Nat) : Nat := h / 64^k % 64

/-- `x` can be reached by `m` used rows that agree with `h`. -/
def Hist (x h m : Nat) (s : ByteArray) : Prop :=
  ∃ Q : Nat → Rw, (Q 0).last F = x ∧
    (∀ k < m, (Q k).y < n ∧ (Q k).e < 7 ∧ dig h k % 8 = (Q k).e ∧ RUsed F (Q k) s) ∧
    ∀ k, k+1 < m → dig h k / 8 = (Q k).j ∧ (Q k).j < 5 ∧ (Q k).y = at' F.suc (5*(Q (k+1)).last F + (Q k).j)

def Lem (x zm m h : Nat) : Prop :=
  ∀ s, Less s₀ s → Hist F n x h m s → ∀ z' : Int, z' ≤ zm → Good F base kap G x z' s

structure Rows (R : Nat → Rw) (d : Nat) : Prop where
  rg : ∀ i < d, (R i).y < n ∧ (R i).j < 5 ∧ (R i).e < 7
  link : ∀ i, i+1 < d → (R (i+1)).y = at' F.suc (5*(R i).last F + (R (i+1)).j)

structure Past (R : Nat → Rw) (d x h : Nat) : Prop where
  x : (R (d-1)).last F = x
  dig : ∀ k < 8, k < d → dig h k = 8*(R (d-1-k)).j + (R (d-1-k)).e

/-- Rows are determined by their ends. -/
structure Inj : Prop where
  l : ∀ y < n, ∀ y' < n, ∀ e < 7, at' F.lst (7*y+e) = at' F.lst (7*y'+e) → y = y'
  s : ∀ x < n, ∀ x' < n, ∀ j < 5, at' F.suc (5*x+j) = at' F.suc (5*x'+j) → x = x'
  lt : ∀ y < n, ∀ e < 7, at' F.lst (7*y+e) < n
end

variable {F : Net} {n : Nat} {s₀ : ByteArray} {base kap G : Int}

theorem Cls.mono {R : Nat → Rw} {l l' d : Nat} {s : ByteArray} (h : Cls F s₀ R l d s) (c : l ≤ l') : Cls F s₀ R l' d s :=
  ⟨h.1,fun i a b => h.2 i (c.trans a) b⟩

theorem ClA.mono {R : Nat → Rw} {d x l l' j : Nat} {z sl sl' : Int} (h : ClA F s₀ base kap G R d x z sl l j)
    (a : sl' ≤ sl) (b : l' ≤ l) : ClA F s₀ base kap G R d x z sl' l' j :=
  fun s c z' hz => h s (c.mono b) z' (by omega)

theorem ClB.mono {R : Nat → Rw} {d y l l' e : Nat} {z sl sl' : Int} (h : ClB F s₀ base kap G R d z sl l y e)
    (a : sl' ≤ sl) (b : l' ≤ l) : ClB F s₀ base kap G R d z sl' l' y e :=
  fun s c z' hz => h s (c.mono b) z' (by omega)

theorem Cls.congr {R R' : Nat → Rw} {l d : Nat} {s : ByteArray} (e : ∀ i < d, R i = R' i) (h : Cls F s₀ R l d s) :
    Cls F s₀ R' l d s := ⟨h.1,fun i a b => e i b ▸ h.2 i a b⟩

theorem ClA.congr {R R' : Nat → Rw} {d x l j : Nat} {z sl : Int} (e : ∀ i < d, R i = R' i)
    (h : ClA F s₀ base kap G R d x z sl l j) : ClA F s₀ base kap G R' d x z sl l j :=
  fun s c => h s (c.congr fun i hi => (e i hi).symm)

theorem ClB.congr {R R' : Nat → Rw} {d y l j : Nat} {z sl : Int} (e : ∀ i < d, R i = R' i)
    (h : ClB F s₀ base kap G R d z sl l y j) : ClB F s₀ base kap G R' d z sl l y j :=
  fun s c => h s (c.congr fun i hi => (e i hi).symm)

theorem gs_snoc (k p : Nat) : gs F s₀ base (k+1) p = gs F s₀ base k p + gain base (look s₀ (at' F.blk (p+k))) := by
  induction k generalizing p with
  | zero => simp [gs]
  | succ k ih =>
    rw [gs, ih, gs, show p+1+k = p+(k+1) by omega]; ring

theorem taken_facts {k p : Nat} {A A' : Int} {s s' : ByteArray} (le : Less s₀ s) (h : taken F base k p A s = some (A',s')) :
    A' = A + gs F s₀ base k p ∧ Less s₀ s' ∧ (∀ c, look s c = 0 → look s' c = 0) ∧
      ∀ i < k, look s' (at' F.blk (p+i)) = 0 := by
  induction k generalizing p A s with
  | zero =>
    simp only [taken] at h; injection h with h; injection h with a b; subst a; subst b
    exact ⟨by simp [gs],le,fun _ h => h,fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    rw [taken] at h; try dsimp only at h
    by_cases u : (look s (at' F.blk p) == 0) = true
    · rw [if_pos u] at h; exact absurd h (by simp)
    · rw [if_neg u] at h
      have eq : look s (at' F.blk p) = look s₀ (at' F.blk p) := by
        rcases le (at' F.blk p) with e|e
        · exact e
        · rw [e] at u; simp at u
      obtain ⟨a,b,c,d⟩ := ih (le.put _) h
      refine ⟨by rw [a, eq, gs]; ring,b,fun q hq => c q (zero_put hq),?_⟩
      intro i hi
      cases i with
      | zero => exact c _ (look_put_zero _ _)
      | succ i => have := d i (by omega); rwa [show p+1+i = p+(i+1) by omega] at this

theorem good_of_rows {x : Nat} {z : Int} {s : ByteArray} (h : ∀ i < 5, Row0 F base kap G (at' F.suc (5*x+i)) z s) :
    Good F base kap G x z s := by
  intro m
  cases m with
  | zero => trivial
  | succ m =>
    intro j hj k hk A' s' t p
    have := h j hj m k (by omega) A' s' t p
    rwa [Nat.zero_add] at this

/-- The row ends. -/
theorem row_done {R : Nat → Rw} {d y e l : Nat} {z sl : Int} (h : ClB F s₀ base kap G R d z sl l y e)
    (he : e = 7 ∨ ∀ s, Cls F s₀ R l d s → look s (at' F.blk (7*y+e)) = 0) :
    ∀ s, Cls F s₀ R l d s → ∀ z' : Int, z' ≤ z+sl → Row0 F base kap G y z' s := by
  intro s c z' hz m k hk A' s' t p
  have lt : k < e := by
    rcases he with he | he
    · omega
    · by_contra q
      change taken F base (k+1) (7*y) _ s = _ at t
      rw [taken_used (by omega : e ≤ k) (he s c)] at t; exact absurd t (by simp)
  have := h s c z' hz k lt A' s' t p
  rw [Nat.zero_add]
  exact ⟨this.1,this.2 m⟩

theorem ClA.next {R : Nat → Rw} {d x l j : Nat} {z sl : Int} (h : ClA F s₀ base kap G R d x z sl l j)
    (r : ∀ s, Cls F s₀ R l d s → ∀ z' : Int, z' ≤ z+sl → Row0 F base kap G (at' F.suc (5*x+j)) z' s) :
    ClA F s₀ base kap G R d x z sl l (j+1) := by
  intro s c z' hz i hi h5
  by_cases q : i = j
  · subst q; exact r s c z' hz
  · exact h s c z' hz i (by omega) h5

/-- One more block, sum still not positive. -/
theorem ClB.low {R : Nat → Rw} {d y e l : Nat} {z sl : Int} (h : ClB F s₀ base kap G R d z sl l y e)
    (v : z + gs F s₀ base (e+1) (7*y) + sl ≤ kap) : ClB F s₀ base kap G R d z sl l y (e+1) := by
  intro s c z' hz k hk A' s' t p
  by_cases q : k = e
  · subst q
    have := (taken_facts c.1 t).1
    omega
  · exact h s c z' hz k (by omega) A' s' t p

/-- One more block, and the state after it is done. -/
theorem ClB.child {R : Nat → Rw} {d y e l lc : Nat} {z sl zc sc : Int} (h : ClB F s₀ base kap G R d z sl l y e)
    (hR : (R d).y = y ∧ (R d).e = e) (v : z + gs F s₀ base (e+1) (7*y) = zc + kap) (hs : sl ≤ sc) (hl : l ≤ lc) (hG : zc + sc ≤ G)
    (g : ∀ s, Cls F s₀ R lc (d+1) s → ∀ z' : Int, z' ≤ zc+sc → Good F base kap G (at' F.lst (7*y+e)) z' s) :
    ClB F s₀ base kap G R d z sl l y (e+1) := by
  intro s c z' hz k hk A' s' t p
  by_cases q : k = e
  · subst q
    obtain ⟨a,b,f,u⟩ := taken_facts c.1 t
    refine ⟨by omega,g s' ⟨b,?_⟩ A' (by omega)⟩
    intro i h1 h2 k' hk'
    by_cases r : i = d
    · subst r; rw [hR.1]; rw [hR.2] at hk'; exact u k' (by omega)
    · exact f _ (c.2 i (by omega) (by omega) k' hk')
  · exact h s c z' hz k (by omega) A' s' t p

theorem dig_eq {a b m k : Nat} (h : a % 2^(6*m-3) = b % 2^(6*m-3)) (hk : k < m) :
    dig a k % 8 = dig b k % 8 ∧ (k+1 < m → dig a k = dig b k) := by
  have p : (64:Nat)^k = 2^(6*k) := by rw [show (64:Nat) = 2^6 by norm_num, ← pow_mul]
  have key : ∀ t, 6*k+t ≤ 6*m-3 → a / 64^k % 2^t = b / 64^k % 2^t := by
    intro t ht
    rw [p, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_add]
    have dv : (2:Nat)^(6*k+t) ∣ 2^(6*m-3) := pow_dvd_pow _ ht
    rw [← Nat.mod_mod_of_dvd a dv, h, Nat.mod_mod_of_dvd b dv]
  constructor
  · unfold dig
    rw [Nat.mod_mod_of_dvd _ (by norm_num), Nat.mod_mod_of_dvd _ (by norm_num)]
    exact key 3 (by omega)
  · intro q; exact key 6 (by omega)

/-- A stored result covers the state. -/
theorem hit_ok {R : Nat → Rw} {d x h hw m zm : Nat} (rows : Rows F n R d) (pa : Past F R d x h) (h1 : 1 ≤ m) (h8 : m ≤ 8) (md : m ≤ d)
    (e : hw % 2^(6*m-3) = h % 2^(6*m-3)) (L : Lem F n s₀ base kap G x zm m hw) :
    ∀ s, Cls F s₀ R (d-m) d s → ∀ z' : Int, z' ≤ zm → Good F base kap G x z' s := by
  intro s c
  refine L s c.1 ⟨fun k => R (d-1-k),pa.x,?_,?_⟩
  · intro k hk
    have r := rows.rg (d-1-k) (by omega)
    refine ⟨r.1,r.2.2,?_,c.2 _ (by omega) (by omega)⟩
    change _ = (R (d-1-k)).e
    rw [(dig_eq e hk).1, pa.dig k (by omega) (by omega)]; omega
  · intro k hk
    have r := rows.rg (d-1-k) (by omega)
    have l := rows.link (d-1-(k+1)) (by omega)
    rw [show d-1-(k+1)+1 = d-1-k by omega] at l
    refine ⟨?_,r.2.1,l⟩
    change _ = (R (d-1-k)).j
    rw [(dig_eq e (by omega : k < m)).2 hk, pa.dig k (by omega) (by omega)]; omega

/-- A finished state may be stored. -/
theorem store_ok {R : Nat → Rw} {d x h m l zm : Nat} (inj : Inj F n) (rows : Rows F n R d) (pa : Past F R d x h)
    (h1 : 1 ≤ m) (h8 : m ≤ 8) (md : m ≤ d) (hl : d - m ≤ l)
    (g : ∀ s, Cls F s₀ R l d s → ∀ z' : Int, z' ≤ zm → Good F base kap G x z' s) : Lem F n s₀ base kap G x zm m h := by
  intro s le ⟨Q,q0,q1,q2⟩
  have key : ∀ k < m, (Q k).y = (R (d-1-k)).y ∧ (Q k).e = (R (d-1-k)).e := by
    have ee : ∀ k < m, (Q k).e = (R (d-1-k)).e := by
      intro k hk
      have r := rows.rg (d-1-k) (by omega)
      have := (q1 k hk).2.2.1
      rw [pa.dig k (by omega) (by omega)] at this; omega
    intro k
    induction k with
    | zero =>
      intro hk
      have r := rows.rg (d-1) (by omega)
      have := ee 0 hk
      refine ⟨?_,this⟩
      have t := q0.trans pa.x.symm
      unfold Rw.last at t
      rw [this] at t
      exact inj.l _ (q1 0 hk).1 _ r.1 _ r.2.2 t
    | succ k ih =>
      intro hk
      have i := ih (by omega)
      have r := rows.rg (d-1-k) (by omega)
      have r' := rows.rg (d-1-(k+1)) (by omega)
      have l := rows.link (d-1-(k+1)) (by omega)
      rw [show d-1-(k+1)+1 = d-1-k by omega] at l
      obtain ⟨a,b,c⟩ := q2 k hk
      rw [pa.dig k (by omega) (by omega)] at a
      have jj : (Q k).j = (R (d-1-k)).j := by omega
      have en := ee (k+1) hk
      refine ⟨?_,en⟩
      have qq := q1 (k+1) hk
      rw [i.1, l, jj] at c
      have t := inj.s _ (inj.lt _ r'.1 _ r'.2.2) _ (inj.lt _ qq.1 _ qq.2.1) _ r.2.1 c
      rw [en] at t
      exact (inj.l _ r'.1 _ qq.1 _ r'.2.2 t).symm
  refine g s ⟨le,?_⟩
  intro i a b k hk
  have := key (d-1-i) (by omega)
  rw [show d-1-(d-1-i) = i by omega] at this
  have u := (q1 (d-1-i) (by omega)).2.2.2 k (by rw [this.2]; exact hk)
  rwa [this.1] at u
end Priced
