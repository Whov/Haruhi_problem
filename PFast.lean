import PWalk
import PFastC

/-! The fast gap search says the same about real chains. -/
namespace Priced
open CoverToChains SuperpermLowerBounds Hunter PreimageChain IntervalBound

theorem look64_eq (s : ByteArray) (p : UInt64) : look64 s p = (look s p.toNat).toUInt64 := by
  unfold look64 look; split <;> rfl

theorem back8 (t : UInt8) : t.toUInt64.toUInt8 = t := by simp

theorem zero64 (t : UInt8) : (t.toUInt64 == 0) = (t == 0) := by
  have : t.toUInt64 = 0 ↔ t = 0 := by
    constructor
    · intro h
      have := congrArg UInt64.toUInt8 h
      rw [back8] at this
      exact this
    · rintro rfl; rfl
  by_cases h : t = 0
  · simp [h]
  · have h' := mt this.mp h
    rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']

/-- `base` is small, so sums do not overflow. -/
theorem add64 {v base : UInt64} {t : UInt8} (hb : base.toNat ≤ 1000) (hv : v.toNat + 2048 < 2^64) :
    (v + base + 4 * t.toUInt64).toNat = v.toNat + base.toNat + 4 * t.toNat := by
  have ht : t.toNat < 256 := t.toNat_lt
  have h4 : (4 * t.toUInt64).toNat = 4 * t.toNat := by
    rw [UInt64.toNat_mul, UInt8.toNat_toUInt64]
    have : (4:UInt64).toNat = 4 := rfl
    rw [this, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, UInt64.toNat_add, h4]
  omega

def livR (base kap b : UInt64) : Nat → UInt64 → UInt64 → ByteArray → Bool
  | 0,_,_,_ => false
  | k+1,w,v,s =>
    let t := look64 s (w &&& 8191)
    if t == 0 then false else
    let v' := v + base + 4*t
    if kap < v' then true else livR base kap b k (if k == 3 then b else w >>> 13) v' s

theorem liv_eq (base kap b w v : UInt64) (s : ByteArray) : liv64 base kap b w v s = livR base kap b 7 w v s := rfl

/-- Blocks in the table from place `pos` on. -/
def tab (S : Net) (pos k : Nat) : List Nat := (List.range k).map fun j => at' S.blk (pos+j)

theorem tab_succ (S : Net) (pos k : Nat) : tab S pos (k+1) = at' S.blk pos :: tab S (pos+1) k := by
  unfold tab
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_def]
  congr 1; omega

theorem live_dead {S : Net} {base kap b : UInt64} (hb : base.toNat ≤ 1000) {k pos : Nat} {w v : UInt64} {A : Int}
    {s s₁ : ByteArray} (bl : blocks64 b k w = tab S pos k) (hv : v.toNat + 2048 * k < 2^64)
    (hA : A = (v.toNat:Int) - kap.toNat) (sm : ∀ j, look s₁ j = look s j ∨ look s₁ j = 0)
    (no : livR base kap b k w v s = false) :
    ∀ e < k, ∀ A' s', taken S (base.toNat:Int) (e+1) pos A s₁ = some (A',s') → A' ≤ 0 := by
  induction k generalizing pos w v A s₁ with
  | zero => intro e h; omega
  | succ k ih =>
    intro e he A' s' h
    rw [blocks64, tab_succ] at bl
    injection bl with b1 b2
    rw [livR] at no
    simp only [look64_eq, zero64, b1] at no
    rw [taken] at h
    try dsimp only at h
    by_cases u : (look s₁ (at' S.blk pos) == 0) = true
    · rw [if_pos u] at h; exact absurd h (by simp)
    · rw [if_neg u] at h
      have eq : look s₁ (at' S.blk pos) = look s (at' S.blk pos) := by
        rcases sm (at' S.blk pos) with e|e
        · exact e
        · rw [e] at u; simp at u
      rw [eq] at u h
      rw [if_neg u] at no
      have ad := add64 (t := look s (at' S.blk pos)) hb (v := v) (lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)) _) hv)
      by_cases big : kap < v + base + 4 * (look s (at' S.blk pos)).toUInt64
      · rw [if_pos big] at no; exact Bool.noConfusion no
      · rw [if_neg big] at no
        have big' : ¬ kap.toNat < (v + base + 4 * (look s (at' S.blk pos)).toUInt64).toNat := fun h => big (UInt64.lt_iff_toNat_lt.mpr h)
        rw [ad] at big'
        have val : A + gain (base.toNat:Int) (look s (at' S.blk pos)) =
            ((v + base + 4 * (look s (at' S.blk pos)).toUInt64).toNat : Int) - kap.toNat := by
          rw [ad, hA]; unfold gain; push_cast; ring
        cases e with
        | zero =>
          simp only [taken] at h
          injection h with h
          injection h with h1 _
          rw [← h1, val, ad]
          omega
        | succ e =>
          have ht : (look s (at' S.blk pos)).toNat < 256 := UInt8.toNat_lt _
          refine ih (s₁ := put s₁ (at' S.blk pos) 0) b2 (by rw [ad]; omega) val ?_ no e (by omega) A' s' h
          intro j
          by_cases c : at' S.blk pos = j
          · right
            subst c
            unfold look put
            by_cases h : at' S.blk pos < s₁.size
            · simp only [dif_pos h]
              split
              · simp [ByteArray.set, ByteArray.getElem_eq_getElem_data]
              · rfl
            · simp only [dif_neg h]
          · rw [look_put_ne c]; exact sm j

theorem ext64_same {base b : UInt64} {f : Nat → UInt64 → ByteArray → ByteArray}
    (ret : ∀ p v s, bad (f p v s) = false → f p v s = s) {k P : Nat} {w v : UInt64} {s : ByteArray}
    (ok : bad (ext64 base b P f k w v s) = false) : ext64 base b P f k w v s = s := by
  induction k generalizing w v s with
  | zero => rfl
  | succ k ih =>
    rw [ext64] at ok ⊢
    simp only [look64_eq, zero64, back8] at ok ⊢
    by_cases used : (look s (w &&& 8191).toNat == 0) = true
    · rw [if_pos used]
    · rw [if_neg used] at ok ⊢
      generalize v + base + 4 * (look s (w &&& 8191).toNat).toUInt64 = u at *
      by_cases bx : bad (ext64 base b P f k (if (k == 3) = true then b else w >>> 13) u (put s (w &&& 8191).toNat 0)) = true
      · rw [if_pos bx] at ok; rw [bx] at ok; exact Bool.noConfusion ok
      · rw [if_neg bx] at ok ⊢
        rw [ih (eq_false_of_ne_true bx)] at ok ⊢
        by_cases by' : bad (f (P-k) u (put s (w &&& 8191).toNat 0)) = true
        · rw [if_pos by'] at ok; rw [by'] at ok; exact Bool.noConfusion ok
        · rw [if_neg by', ret _ _ _ (eq_false_of_ne_true by'), put_back]

theorem ext64_ok {S : Net} {base kap b : UInt64} (hb : base.toNat ≤ 1000) {f : Nat → UInt64 → ByteArray → ByteArray}
    (ret : ∀ p v s, bad (f p v s) = false → f p v s = s) {k pos P : Nat} {w v : UInt64} {A : Int}
    {s : ByteArray} (bl : blocks64 b k w = tab S pos k) (hv : v.toNat + 2048 * k < 2^64)
    (hA : A = (v.toNat:Int) - kap.toNat) (ok : bad (ext64 base b P f k w v s) = false) :
    ext64 base b P f k w v s = s ∧
    ∀ e < k, ∀ A' s', taken S (base.toNat:Int) (e+1) pos A s = some (A',s') →
      ∃ u : UInt64, A' = (u.toNat:Int) - kap.toNat ∧ bad (f (P-(k-1-e)) u s') = false := by
  induction k generalizing pos w v A s with
  | zero => exact ⟨rfl, fun e h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    rw [blocks64, tab_succ] at bl
    injection bl with b1 b2
    rw [ext64] at ok ⊢
    simp only [look64_eq, zero64, b1, back8] at ok ⊢
    by_cases used : (look s (at' S.blk pos) == 0) = true
    · rw [if_pos used]
      refine ⟨rfl,?_⟩
      intro e _ A' s' h
      rw [taken] at h
      try dsimp only at h
      rw [if_pos used] at h
      exact absurd h (by simp)
    · rw [if_neg used] at ok ⊢
      have ht : (look s (at' S.blk pos)).toNat < 256 := UInt8.toNat_lt _
      have ad := add64 (t := look s (at' S.blk pos)) hb (v := v) (lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)) _) hv)
      have val : A + gain (base.toNat:Int) (look s (at' S.blk pos)) =
          ((v + base + 4 * (look s (at' S.blk pos)).toUInt64).toNat : Int) - kap.toNat := by
        rw [ad, hA]; unfold gain; push_cast; ring
      generalize hu : v + base + 4 * (look s (at' S.blk pos)).toUInt64 = u at *
      by_cases bx : bad (ext64 base b P f k (if (k == 3) = true then b else w >>> 13) u (put s (at' S.blk pos) 0)) = true
      · rw [if_pos bx] at ok; rw [bx] at ok; exact Bool.noConfusion ok
      · rw [if_neg bx] at ok ⊢
        obtain ⟨e1,more⟩ := ih (pos := pos+1) (A := A + gain (base.toNat:Int) (look s (at' S.blk pos))) b2
          (by rw [ad]; omega) val (eq_false_of_ne_true bx)
        rw [e1] at ok ⊢
        by_cases by' : bad (f (P-k) u (put s (at' S.blk pos) 0)) = true
        · rw [if_pos by'] at ok; rw [by'] at ok; exact Bool.noConfusion ok
        · have by2 : bad (f (P-k) u (put s (at' S.blk pos) 0)) = false := eq_false_of_ne_true by'
          rw [if_neg by', ret _ _ _ by2, put_back]
          refine ⟨rfl,?_⟩
          intro e he A' s' h
          rw [taken] at h
          try dsimp only at h
          rw [if_neg used] at h
          cases e with
          | zero =>
            simp only [taken] at h
            injection h with h
            injection h with h1 h2
            subst h1; subst h2
            exact ⟨u,val,by2⟩
          | succ e =>
            obtain ⟨u',p,q⟩ := more e (by omega) A' s' h
            exact ⟨u',p,by rwa [show k-1-e = k+1-1-(e+1) by omega] at q⟩

theorem fiveP_ok {S : Pack} {g : Nat → ByteArray → ByteArray}
    (ret : ∀ y s, bad (g y s) = false → g y s = s)
    {x n : Nat} {s : ByteArray} (ok : bad (fiveP S g x n s) = false) :
    fiveP S g x n s = s ∧ ∀ j < n, bad (g (at' S.suc (5*x+j)) s) = false := by
  induction n generalizing s with
  | zero => exact ⟨rfl, fun j h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    rw [fiveP] at ok ⊢
    try dsimp only at ok ⊢
    by_cases b : bad (g (at' S.suc (5*x+n)) s) = true
    · rw [if_pos b] at ok; rw [b] at ok; exact Bool.noConfusion ok
    · rw [if_neg b] at ok ⊢
      have b' : bad (g (at' S.suc (5*x+n)) s) = false := by simpa using b
      rw [ret _ _ b'] at ok ⊢
      obtain ⟨e,m⟩ := ih ok
      refine ⟨e,?_⟩
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
      · exact m j h
      · exact b'

section
variable {F : Net} {S : Pack} {N : Nat} {base kap top : UInt64}

theorem go_ret {go : Nat → UInt64 → ByteArray → ByteArray}
    (ret : ∀ x z s, bad (go x z s) = false → go x z s = s) (p : Nat) (v : UInt64) (s : ByteArray)
    (h : bad (if v ≤ kap then s else if top < v then ByteArray.empty else go (at' S.lst p) (v-kap) s) = false) :
    (if v ≤ kap then s else if top < v then ByteArray.empty else go (at' S.lst p) (v-kap) s) = s := by
  split at h
  · next c => rw [if_pos c]
  · next c =>
    rw [if_neg c]
    split at h
    · simp [bad] at h
    · next d => rw [if_neg d]; exact ret _ _ _ h

theorem row64_same {go : Nat → UInt64 → ByteArray → ByteArray}
    (ret : ∀ x z s, bad (go x z s) = false → go x z s = s) {y : Nat} {z : UInt64} {s : ByteArray}
    (ok : bad (row64 S base kap top go z y s) = false) : row64 S base kap top go z y s = s := by
  unfold row64 at ok ⊢
  try dsimp only at ok ⊢
  by_cases l : liv64 base kap (at64 S.rows (2*y+1)) (at64 S.rows (2*y)) z s = true
  · rw [if_pos l] at ok ⊢
    exact ext64_same (go_ret ret) ok
  · rw [if_neg l]

theorem run64_same (n x : Nat) (z : UInt64) (s : ByteArray)
    (ok : bad (gapRun64 S base kap top n x z s) = false) : gapRun64 S base kap top n x z s = s := by
  induction n generalizing x z s with
  | zero => simp [gapRun64, bad] at ok
  | succ n ih =>
    rw [gapRun64] at ok ⊢
    exact (fiveP_ok (fun y s h => row64_same ih h) ok).1

theorem row64_ret {go : Nat → UInt64 → ByteArray → ByteArray}
    (ret : ∀ x z s, bad (go x z s) = false → go x z s = s) (hb : base.toNat ≤ 1000)
    (pk : packOK F S N = true) {y : Nat} (hy : y < N) {z : UInt64} (hz : z.toNat + 2^20 < 2^64) {s : ByteArray}
    (ok : bad (row64 S base kap top go z y s) = false) :
    row64 S base kap top go z y s = s ∧
    ∀ e < 7, ∀ A' s', taken F (base.toNat:Int) (e+1) (7*y) ((z.toNat:Int) - kap.toNat) s = some (A',s') →
      0 < A' → ∃ u : UInt64, A' = u.toNat ∧ u.toNat + kap.toNat ≤ top.toNat ∧ bad (go (at' S.lst (7*y+e)) u s') = false := by
  have bl : blocks64 (at64 S.rows (2*y+1)) 7 (at64 S.rows (2*y)) = tab F (7*y) 7 :=
    eq_of_beq (List.all_eq_true.mp pk y (List.mem_range.mpr hy))
  unfold row64 at ok ⊢
  try dsimp only at ok ⊢
  by_cases l : liv64 base kap (at64 S.rows (2*y+1)) (at64 S.rows (2*y)) z s = true
  · rw [if_pos l] at ok ⊢
    obtain ⟨a,b⟩ := ext64_ok (S := F) (kap := kap) hb (go_ret ret) bl (by omega) rfl ok
    refine ⟨a,?_⟩
    intro e he A' s' h pos
    obtain ⟨u,hu,q⟩ := b e he A' s' h
    try dsimp only at q
    have c1 : ¬ u ≤ kap := by
      intro c
      have := UInt64.le_iff_toNat_le.mp c
      omega
    rw [if_neg c1] at q
    by_cases c2 : top < u
    · rw [if_pos c2] at q; simp [bad] at q
    · rw [if_neg c2] at q
      have c2' : ¬ top.toNat < u.toNat := fun h => c2 (UInt64.lt_iff_toNat_lt.mpr h)
      have c1' : ¬ u.toNat ≤ kap.toNat := fun h => c1 (UInt64.le_iff_toNat_le.mpr h)
      have sub : (u - kap).toNat = u.toNat - kap.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      refine ⟨u - kap,by rw [sub]; omega,by rw [sub]; omega,?_⟩
      rwa [show 7*y+6-(7-1-e) = 7*y+e by omega] at q
  · rw [if_neg l]
    refine ⟨rfl,?_⟩
    intro e he A' s' h pos
    have l' : livR base kap (at64 S.rows (2*y+1)) 7 (at64 S.rows (2*y)) z s = false := by
      rw [← liv_eq]; simpa using l
    have := live_dead (S := F) hb bl (by omega) rfl (fun j => Or.inl rfl) l' e he A' s' h
    omega

theorem run64_ret (hb : base.toNat ≤ 1000) (pk : packOK F S N = true) (sucs : ∀ i, at' S.suc i < N)
    (ht : top.toNat + 2^20 < 2^64) {n x : Nat} {z : UInt64} (hz : z.toNat + kap.toNat ≤ top.toNat)
    {s : ByteArray} (ok : bad (gapRun64 S base kap top n x z s) = false) :
    gapRun64 S base kap top n x z s = s ∧
    ∀ m, n = m+1 → ∀ j < 5, ∀ e < 7, ∀ A' s',
      taken F (base.toNat:Int) (e+1) (7 * at' S.suc (5*x+j)) ((z.toNat:Int) - kap.toNat) s = some (A',s') →
      0 < A' → ∃ u : UInt64, A' = u.toNat ∧ u.toNat + kap.toNat ≤ top.toNat ∧
        bad (gapRun64 S base kap top m (at' S.lst (7 * at' S.suc (5*x+j) + e)) u s') = false := by
  cases n with
  | zero => simp [gapRun64, bad] at ok
  | succ n =>
    refine ⟨run64_same _ _ _ _ ok,?_⟩
    intro m hm j hj e he A' s' h pos
    have hm' : n = m := by omega
    subst hm'
    rw [gapRun64] at ok
    have g := (fiveP_ok (fun y s h => row64_same (run64_same n) h) ok).2 j hj
    exact (row64_ret (run64_same n) hb pk (sucs _) (by omega) g).2 e he A' s' h pos

theorem fast64_ok (hb : base.toNat ≤ 1000) (pk : packOK F S N = true) (ht : top.toNat + 2^20 < 2^64) {fuel n : Nat}
    (hn : n ≤ N) {s : ByteArray} (ok : bad (gapFast64 S base kap top fuel n s) = false) :
    gapFast64 S base kap top fuel n s = s ∧ ∀ y < n, ∀ e < 7, ∀ A' s',
      taken F (base.toNat:Int) (e+1) (7*y) (0 - kap.toNat) s = some (A',s') →
      0 < A' → ∃ u : UInt64, A' = u.toNat ∧ u.toNat + kap.toNat ≤ top.toNat ∧
        bad (gapRun64 S base kap top fuel (at' S.lst (7*y+e)) u s') = false := by
  induction n generalizing s with
  | zero => exact ⟨rfl, fun y h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    rw [gapFast64] at ok ⊢
    try dsimp only at ok ⊢
    by_cases b : bad (row64 S base kap top (gapRun64 S base kap top fuel) 0 n s) = true
    · rw [if_pos b] at ok; rw [b] at ok; exact Bool.noConfusion ok
    · have b' := eq_false_of_ne_true b
      have e1 := row64_same (run64_same fuel) b'
      rw [if_neg b, e1] at ok ⊢
      obtain ⟨p,q⟩ := ih (by omega) ok
      refine ⟨p,?_⟩
      intro y hy e he A' s' h pos
      rcases Nat.lt_succ_iff_lt_or_eq.mp hy with h1|rfl
      · exact q y h1 e he A' s' h pos
      · exact (row64_ret (run64_same fuel) hb pk (by omega) (by decide) b').2 e he A' s' (by simpa using h) pos

theorem fast_walk {G : Int} (hb : base.toNat ≤ 1000) (pk : packOK netF S N = true)
    (hS : S.lst = netF.lst ∧ S.suc = netF.suc) (sucs : ∀ i, at' netF.suc i < N)
    (ht : top.toNat + 2^20 < 2^64) (hG : (top.toNat:Int) = kap.toNat + G) {s₀ : ByteArray} (size : s₀.size = 5040)
    (L : List R) {n : Nat} {x : R} {z : UInt64} {s : ByteArray} {O : Vtx 8 → Prop} (lx : 1 ≤ x.len)
    (ok : bad (gapRun64 S base kap top n (idx x.lastEntry) z s) = false)
    (rep : Rep s₀ s (fun o => o ∈ x.entries ∨ O o)) (h : Loose s₀ (fun o => o ∈ x.entries ∨ O o) L)
    (fo : Follows fwd x L) (hz : z.toNat + kap.toNat ≤ top.toNat)
    (pos : ∀ a b, L = a ++ b → a ≠ [] → 0 < (z.toNat:Int) + total' (score base.toNat (-kap.toNat) s₀) a) :
    (z.toNat:Int) + total' (score base.toNat (-kap.toNat) s₀) L ≤ G := by
  induction L generalizing n x z s O with
  | nil => simp only [total', List.map_nil, List.sum_nil]; omega
  | cons y t ih =>
    cases n with
    | zero => simp [gapRun64, bad] at ok
    | succ n =>
      obtain ⟨j,hj,e⟩ := fwd.suc_ok x y fo.1 (next_apart lx h)
      obtain ⟨s',a,r,l⟩ := row_step (d := fwd) (base := base.toNat) (off := -kap.toNat) (z := z.toNat) size rep h
      have sz := h.lens y (by simp)
      have e' : at' netF.suc (5*idx x.lastEntry+j) = idx y.entry := e
      have p1 := pos [y] t rfl (by simp)
      simp only [total', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at p1
      obtain ⟨u,hu,ub,st⟩ := (run64_ret hb pk (fun i => by rw [hS.2]; exact sucs i) ht hz ok).2 n rfl j hj (y.len-1) (by omega) _ s'
        (by rw [hS.2, e', Int.sub_eq_add_neg]; exact a) p1
      rw [hS.2, e', hS.1, show at' netF.lst (7*idx y.entry+(y.len-1)) = idx y.lastEntry from l] at st
      have := ih (O := fun o => o ∈ x.entries ∨ O o) sz.1 st r h.tail fo.2 ub
        (by
          intro a b hab ne
          have := pos (y::a) b (by rw [hab]; rfl) (by simp)
          rw [← hu]
          simpa only [total', List.map_cons, List.sum_cons, Int.add_assoc] using this)
      rw [← hu] at this
      simpa only [total', List.map_cons, List.sum_cons, Int.add_assoc] using this

/-- The fast search gives the same bound as `gap_all`. -/
theorem fast_all {G : Int} (hb : base.toNat ≤ 1000) (pk : packOK netF S bk.words.size = true)
    (hS : S.lst = netF.lst ∧ S.suc = netF.suc) (sucs : ∀ i, at' netF.suc i < bk.words.size)
    (ht : top.toNat + 2^20 < 2^64) (hG : (top.toNat:Int) = kap.toNat + G) (h0 : 0 ≤ G) {s₀ : ByteArray} (size : s₀.size = 5040)
    {n : Nat} (ok : bad (gapFast64 S base kap top n bk.words.size s₀) = false)
    {L : List R} (h : Loose s₀ (fun _ => False) L)
    (fo : ∀ y t, L = y::t → Follows fwd y t)
    (pos : ∀ a b, L = a ++ b → a ≠ [] → 0 < total' (score base.toNat (-kap.toNat) s₀) a) :
    total' (score base.toNat (-kap.toNat) s₀) L ≤ G := by
  cases L with
  | nil => simpa [total'] using h0
  | cons y t =>
    have sz := h.lens y (by simp)
    obtain ⟨s',a,r,l⟩ := row_step (d := fwd) (base := base.toNat) (off := -kap.toNat) (z := 0) size
      (s := s₀) (O := fun _ => False) (fun _ _ _ => rfl) h
    have p1 := pos [y] t rfl (by simp)
    simp only [total', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at p1
    obtain ⟨u,hu,ub,st⟩ := (fast64_ok hb pk ht (le_refl _) ok).2 (idx y.entry) (code_idx y.entry).2 (y.len-1) (by omega) _ s'
      (by rw [Int.sub_eq_add_neg]; exact a) (by rw [Int.zero_add]; exact p1)
    rw [hS.1, show at' netF.lst (7*idx y.entry+(y.len-1)) = idx y.lastEntry from l] at st
    rw [Int.zero_add] at hu
    have := fast_walk (O := fun _ => False) hb pk hS sucs ht hG size t sz.1 st r h.tail (fo y t rfl) ub
      (by
        intro a b hab ne
        have := pos (y::a) b (by rw [hab]; rfl) (by simp)
        rw [← hu]
        simpa only [total', List.map_cons, List.sum_cons] using this)
    rw [← hu] at this
    simpa only [total', List.map_cons, List.sum_cons] using this
end
end Priced
