/-!
Depth-first search over chains of rows with a price on every block.
A board is a byte array with one byte per block: 0 means used, any other byte is the price code.
A failed search returns an array of size 0. Nothing here mentions superpermutations.
-/
namespace Priced

@[inline] def look (s : ByteArray) (i : Nat) : UInt8 := if h : i < s.size then s[i] else 0
@[inline] def put (s : ByteArray) (i : Nat) (t : UInt8) : ByteArray :=
  if h : i < s.size then s.set i t else s
@[inline] def bad (s : ByteArray) : Bool := s.size == 0

theorem size_put (s : ByteArray) (i : Nat) (t : UInt8) : (put s i t).size = s.size := by
  unfold put; split
  · exact Array.size_set _
  · rfl

theorem look_put_ne {s : ByteArray} {i j : Nat} {t : UInt8} (h : i ≠ j) :
    look (put s i t) j = look s j := by
  unfold look
  simp only [size_put]
  split
  · next hj =>
    unfold put
    split
    · simp [ByteArray.set, ByteArray.getElem_eq_getElem_data, Array.getElem_set, h]
    · rfl
  · rfl

theorem put_back (s : ByteArray) (i : Nat) (t : UInt8) : put (put s i t) i (look s i) = s := by
  by_cases h : i < s.size
  · have h' : i < (put s i t).size := by rw [size_put]; exact h
    unfold look
    rw [dif_pos h, put, dif_pos h']
    simp only [put, dif_pos h, ByteArray.set]
    apply ByteArray.ext
    simp [ByteArray.getElem_eq_getElem_data]
  · have h' : ¬ i < (put s i t).size := by rw [size_put]; exact h
    rw [put, dif_neg h', put, dif_neg h]

/-- Tables: `blk` and `lst` have 7 entries for every row start, `suc` has 5. -/
structure Net where
  blk : Array Nat
  lst : Array Nat
  suc : Array Nat

@[inline] def at' (a : Array Nat) (i : Nat) : Nat := if h : i < a.size then a[i] else 0

@[inline] def gain (base : Int) (t : UInt8) : Int := base + 4 * (t.toNat : Int)

/-- Take the blocks of a row one after another; call `f` on every length, longest first.
`f` gets the last block, the number of blocks not taken, the sum and the board. -/
@[specialize] def ext (S : Net) (base : Int) (f : Nat → Nat → Int → ByteArray → ByteArray) :
    Nat → Nat → Int → ByteArray → ByteArray
  | 0,_,_,s => s
  | k+1,pos,v,s =>
    let c := at' S.blk pos
    let t := look s c
    if t == 0 then s else
    let v' := v + gain base t
    let r := ext S base f k (pos+1) v' (put s c 0)
    if bad r then r else
    let r := f (at' S.lst pos) k v' r
    if bad r then r else put r c t

/-- The five rows after a last block `x`. -/
@[specialize] def five (S : Net) (g : Nat → ByteArray → ByteArray) (x : Nat) :
    Nat → ByteArray → ByteArray
  | 0,s => s
  | j+1,s =>
    let r := g (7 * at' S.suc (5*x+j)) s
    if bad r then r else five S g x j r

inductive Verdict | cut | fail | go

/-- The search. `z` is the priced sum so far, `u` any further state; `nx u k` is the state after a row
with `k` blocks missing, and `D` decides what to do with a chain. Running out of fuel is a failure. -/
@[specialize] def run {σ : Type} (S : Net) (base off : Int) (nx : σ → Nat → Nat → σ) (D : Int → σ → Verdict) :
    Nat → Nat → Int → σ → ByteArray → ByteArray
  | 0,_,_,_,_ => ByteArray.empty
  | n+1,x,z,u,s =>
    five S (fun y s => ext S base (fun x' k v s =>
      let u' := nx u y k
      match D v u' with
      | .cut => s
      | .fail => ByteArray.empty
      | .go => run S base off nx D n x' v u' s) 7 y (z+off) s) x 5 s

def Returns (f : Nat → Nat → Int → ByteArray → ByteArray) : Prop :=
  ∀ x k v s, bad (f x k v s) = false → f x k v s = s

/-- The board and the sum after taking `e` blocks from position `pos`. -/
def taken (S : Net) (base : Int) : Nat → Nat → Int → ByteArray → Option (Int × ByteArray)
  | 0,_,v,s => some (v,s)
  | e+1,pos,v,s =>
    let c := at' S.blk pos
    if look s c == 0 then none else taken S base e (pos+1) (v + gain base (look s c)) (put s c 0)

theorem ext_ok {S : Net} {base : Int} {f : Nat → Nat → Int → ByteArray → ByteArray} (ret : Returns f)
    {k pos : Nat} {v : Int} {s : ByteArray} (ok : bad (ext S base f k pos v s) = false) :
    ext S base f k pos v s = s ∧
    ∀ e < k, ∀ v' s', taken S base (e+1) pos v s = some (v',s') →
      bad (f (at' S.lst (pos+e)) (k-1-e) v' s') = false := by
  induction k generalizing pos v s with
  | zero => exact ⟨rfl, fun e h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    rw [ext] at ok ⊢
    simp only at ok ⊢
    by_cases used : (look s (at' S.blk pos) == 0) = true
    · rw [if_pos used]
      refine ⟨rfl,?_⟩
      intro e _ v' s' h
      rw [taken] at h
      simp [used] at h
    · rw [if_neg used] at ok ⊢
      generalize hc : at' S.blk pos = c at *
      generalize ht : look s c = t at *
      generalize hr : ext S base f k (pos+1) (v + gain base t) (put s c 0) = r at *
      by_cases b1 : bad r = true
      · rw [if_pos b1] at ok; rw [b1] at ok; contradiction
      · rw [if_neg b1] at ok ⊢
        have b1' : bad r = false := by simpa using b1
        rw [← hr] at b1'
        obtain ⟨e1,more⟩ := ih b1'
        rw [hr] at e1
        subst e1
        by_cases b2 : bad (f (at' S.lst pos) k (v + gain base t) (put s c 0)) = true
        · rw [if_pos b2] at ok; rw [b2] at ok; contradiction
        · rw [if_neg b2] at ok ⊢
          have b2' : bad (f (at' S.lst pos) k (v + gain base t) (put s c 0)) = false := by simpa using b2
          rw [ret _ _ _ _ b2', ← ht, put_back]
          refine ⟨rfl,?_⟩
          intro e he v' s' h
          rw [taken] at h
          simp only [hc, ht, used] at h
          cases e with
          | zero =>
            simp only [taken] at h
            injection h with h
            injection h with h1 h2
            subst h1; subst h2
            simpa using b2'
          | succ e =>
            have := more e (by omega) v' s' (by simpa using h)
            rwa [show pos + 1 + e = pos + (e+1) by omega, show k - 1 - e = k + 1 - 1 - (e+1) by omega] at this

theorem five_ok {S : Net} {g : Nat → ByteArray → ByteArray}
    (ret : ∀ y s, bad (g y s) = false → g y s = s)
    {x n : Nat} {s : ByteArray} (ok : bad (five S g x n s) = false) :
    five S g x n s = s ∧ ∀ j < n, bad (g (7 * at' S.suc (5*x+j)) s) = false := by
  induction n generalizing s with
  | zero => exact ⟨rfl, fun j h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    rw [five] at ok ⊢
    try dsimp only at ok ⊢
    by_cases b : bad (g (7 * at' S.suc (5*x+n)) s) = true
    · rw [if_pos b] at ok; rw [b] at ok; contradiction
    · rw [if_neg b] at ok ⊢
      have b' : bad (g (7 * at' S.suc (5*x+n)) s) = false := by simpa using b
      rw [ret _ _ b'] at ok ⊢
      obtain ⟨e,m⟩ := ih ok
      refine ⟨e,?_⟩
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
      · exact m j h
      · exact b'

theorem run_returns {σ : Type} {S : Net} {base off : Int} {nx : σ → Nat → Nat → σ} {D : Int → σ → Verdict}
    {n x : Nat} {z : Int} {u : σ} {s : ByteArray} (ok : bad (run S base off nx D n x z u s) = false) :
    run S base off nx D n x z u s = s ∧
    ∀ m, n = m+1 → ∀ j < 5, ∀ e < 7, ∀ v s',
      taken S base (e+1) (7 * at' S.suc (5*x+j)) (z+off) s = some (v,s') →
      match D v (nx u (7 * at' S.suc (5*x+j)) (6-e)) with
      | .cut => True
      | .fail => False
      | .go => bad (run S base off nx D m (at' S.lst (7 * at' S.suc (5*x+j) + e)) v
          (nx u (7 * at' S.suc (5*x+j)) (6-e)) s') = false := by
  induction n generalizing x z u s with
  | zero => simp [run, bad] at ok
  | succ n ih =>
    rw [run] at ok ⊢
    have ret : ∀ y, Returns (fun x' k v s =>
      let u' := nx u y k
      match D v u' with
      | .cut => s
      | .fail => ByteArray.empty
      | .go => run S base off nx D n x' v u' s) := by
      intro y x' k v s h
      dsimp only at h ⊢
      cases w : D v (nx u y k) with
      | cut => rfl
      | fail => simp [w, bad] at h
      | go => rw [w] at h; exact (ih h).1
    have fo := five_ok (fun y s h => (ext_ok (ret y) h).1) ok
    refine ⟨fo.1,?_⟩
    intro m hm j hj e he v s' h
    have hm' : n = m := by omega
    subst hm'
    have := (ext_ok (ret _) (fo.2 j hj)).2 e he v s' h
    dsimp only at this
    rw [show 7 - 1 - e = 6 - e by omega] at this
    cases w : D v (nx u (7 * at' S.suc (5*x+j)) (6-e)) with
    | cut => trivial
    | fail => simp [w, bad] at this
    | go => rw [w] at this; exact this

/-- Start from every row in turn. -/
@[specialize] def sweep (g : Nat → ByteArray → ByteArray) : Nat → ByteArray → ByteArray
  | 0,s => s
  | j+1,s =>
    let r := g (7*j) s
    if bad r then r else sweep g j r

theorem sweep_ok {g : Nat → ByteArray → ByteArray}
    (ret : ∀ y s, bad (g y s) = false → g y s = s)
    {n : Nat} {s : ByteArray} (ok : bad (sweep g n s) = false) :
    sweep g n s = s ∧ ∀ j < n, bad (g (7*j) s) = false := by
  induction n generalizing s with
  | zero => exact ⟨rfl, fun j h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    rw [sweep] at ok ⊢
    try dsimp only at ok ⊢
    by_cases b : bad (g (7*n) s) = true
    · rw [if_pos b] at ok; rw [b] at ok; contradiction
    · rw [if_neg b] at ok ⊢
      have b' : bad (g (7*n) s) = false := by simpa using b
      rw [ret _ _ b'] at ok ⊢
      obtain ⟨e,m⟩ := ih ok
      refine ⟨e,?_⟩
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
      · exact m j h
      · exact b'

/-- Gap search: chains with positive sums; a sum above `G` is a failure. -/
@[inline] def gapD (G : Int) (v : Int) (_ : Unit) : Verdict :=
  if v ≤ 0 then .cut else if G < v then .fail else .go

@[specialize] def body {σ : Type} (S : Net) (base off : Int) (nx : σ → Nat → Nat → σ) (D : Int → σ → Verdict)
    (n : Nat) (z : Int) (u : σ) (y : Nat) (s : ByteArray) : ByteArray :=
  ext S base (fun x' k v s =>
      let u' := nx u y k
      match D v u' with
      | .cut => s
      | .fail => ByteArray.empty
      | .go => run S base off nx D n x' v u' s) 7 y (z+off) s

theorem body_ok {σ : Type} {S : Net} {base off : Int} {nx : σ → Nat → Nat → σ} {D : Int → σ → Verdict}
    {n y : Nat} {z : Int} {u : σ} {s : ByteArray} (ok : bad (body S base off nx D n z u y s) = false) :
    body S base off nx D n z u y s = s ∧
    ∀ e < 7, ∀ v s', taken S base (e+1) y (z+off) s = some (v,s') →
      match D v (nx u y (6-e)) with
      | .cut => True
      | .fail => False
      | .go => bad (run S base off nx D n (at' S.lst (y + e)) v (nx u y (6-e)) s') = false := by
  have ret : Returns (fun x' k v s =>
      let u' := nx u y k
      match D v u' with
      | .cut => s
      | .fail => ByteArray.empty
      | .go => run S base off nx D n x' v u' s) := by
    intro x' k v s h
    dsimp only at h ⊢
    cases w : D v (nx u y k) with
    | cut => rfl
    | fail => simp [w, bad] at h
    | go => rw [w] at h; exact (run_returns h).1
  unfold body at ok ⊢
  refine ⟨(ext_ok ret ok).1,?_⟩
  intro e he v s' h
  have := (ext_ok ret ok).2 e he v s' h
  dsimp only at this
  rw [show 7 - 1 - e = 6 - e by omega] at this
  cases w : D v (nx u y (6-e)) with
  | cut => trivial
  | fail => simp [w, bad] at this
  | go => rw [w] at this; exact this

def gapScan (S : Net) (base off G : Int) (rows fuel : Nat) (s : ByteArray) : ByteArray :=
  sweep (body S base off (fun _ _ _ => ()) (gapD G) fuel 0 ()) rows s

/-- Side search. State: unpriced sum. Fails above `lim`; drops chains that cannot get above `lim`
because the rest scores at most `G`, and, if `down`, chains with a positive unpriced sum. -/
@[inline] def sideD (G lim : Int) (down : Bool) (v u : Int) : Verdict :=
  if down && decide (0 < u) then .cut else if lim < v then .fail else if v + G ≤ lim then .cut else .go

def sideScan (S : Net) (base off G lim : Int) (down : Bool) (a₀ b₀ : Int) (fuel x : Nat) (s : ByteArray) : ByteArray :=
  run S base off (fun u _ k => u + a₀ - b₀ * (k:Int)) (sideD G lim down) fuel x 0 0 s

end Priced
