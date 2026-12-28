import GapSound

/-!
# The lower bound from an abstract automaton of gap words

The chain is read letter by letter. After a letter of the long memory the state is a gap word of the
automaton and the number `z` of perfect sections since then; after any other letter only the letter itself
and the window flag are remembered.
-/

namespace SuperpermLowerBounds.Tropic.GapA

open Hunter PreimageChain SuperpermutationBounds S ChainC
open GapEval Gap

theorem isStd_iff {k m d t : Nat} : isStd k m d t = true ↔ d = 2 ∧ t = 4 ∧ m ≤ k - 4 := by
  unfold isStd
  simp [Nat.ble_eq, and_assoc]


/-! ### Letters

The letter `c < 32` is a gap of `c` perfect sections and then a section that lost one piece; the
letter `32 + g` is a gap of `g` perfect sections and then a section that lost two pieces. -/

/-- The number of pieces of a letter. -/
def pl (k c : Nat) : Nat := bif Nat.blt c 32 then (k - 3) * c + (k - 4) else (k - 3) * (c - 32) + (k - 5)

/-- The number of sections of a letter. -/
def gn (c : Nat) : Nat := bif Nat.blt c 32 then c + 1 else c - 31

/-- What a letter costs. -/
def ls (q c : Nat) : Nat := bif Nat.blt c 32 then 2 * q else 4 * q

theorem blt_true {a b : Nat} (h : a < b) : Nat.blt a b = true := by simpa using h
theorem blt_false {a b : Nat} (h : ¬ a < b) : Nat.blt a b = false := by
  rw [Bool.eq_false_iff]; intro h'; exact h (by simpa using h')

theorem pl_lt {k c : Nat} (h : c < 32) : pl k c = (k - 3) * c + (k - 4) := by unfold pl; rw [blt_true h]; rfl
theorem pl_ge {k c : Nat} (h : ¬ c < 32) : pl k c = (k - 3) * (c - 32) + (k - 5) := by unfold pl; rw [blt_false h]; rfl
theorem gn_lt {c : Nat} (h : c < 32) : gn c = c + 1 := by unfold gn; rw [blt_true h]; rfl
theorem gn_ge {c : Nat} (h : ¬ c < 32) : gn c = c - 31 := by unfold gn; rw [blt_false h]; rfl
theorem ls_lt {q c : Nat} (h : c < 32) : ls q c = 2 * q := by unfold ls; rw [blt_true h]; rfl
theorem ls_ge {q c : Nat} (h : ¬ c < 32) : ls q c = 4 * q := by unfold ls; rw [blt_false h]; rfl

/-- The pieces of a word of letters. -/
def rawA (k : Nat) (gs : List Nat) : List (Nat × Nat) := gs.flatMap fun c => stream k (pl k c)

theorem rawA_append (k : Nat) (a b : List Nat) : rawA k (a ++ b) = rawA k a ++ rawA k b := by simp [rawA]
theorem rawA_single (k c : Nat) : rawA k [c] = stream k (pl k c) := by simp [rawA]

/-- `a` is empty, or it is an end of `b` whose first gap may be cut. -/
def SufA (a b : List Nat) : Prop :=
  a = [] ∨ ∃ pre g g' r, b = pre ++ g :: r ∧ a = g' :: r ∧ g' ≤ g ∧ (g < 32 ∨ 32 ≤ g')

theorem SufA.refl (a : List Nat) : SufA a a := by
  cases a with
  | nil => exact Or.inl rfl
  | cons g r => exact Or.inr ⟨[], g, g, r, rfl, rfl, le_refl _, by omega⟩

theorem SufA.trans {a b c : List Nat} (h1 : SufA a b) (h2 : SufA b c) : SufA a c := by
  rcases h1 with rfl | ⟨pre, g, g', r, rfl, rfl, hg, hg2⟩
  · exact Or.inl rfl
  · rcases h2 with h | ⟨pre2, x, x', r2, rfl, h, hx, hx2⟩
    · simp at h
    · cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr ⟨pre2, x, g', r, rfl, rfl, by omega, by omega⟩
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr ⟨pre2 ++ x :: ys, g, g', r, by simp, rfl, hg, hg2⟩

theorem SufA.append {a b : List Nat} (h : SufA a b) (g : Nat) : SufA (a ++ [g]) (b ++ [g]) := by
  rcases h with rfl | ⟨pre, x, x', r, rfl, rfl, hx⟩
  · exact Or.inr ⟨b, g, g, [], rfl, rfl, le_refl _, by omega⟩
  · exact Or.inr ⟨pre, x, x', r ++ [g], by simp, by simp, hx⟩

theorem pl_cut {k x x' : Nat} (hx : x' ≤ x) (h : x < 32 ∨ 32 ≤ x') : pl k x = (k - 3) * (x - x') + pl k x' := by
  by_cases h1 : x < 32
  · rw [pl_lt h1, pl_lt (show x' < 32 by omega), ← Nat.add_assoc, ← Nat.mul_add]; congr 2; omega
  · rw [pl_ge h1, pl_ge (show ¬ x' < 32 by omega), ← Nat.add_assoc, ← Nat.mul_add]; congr 2; omega

theorem SufA.raw {k : Nat} {a b : List Nat} (h : SufA a b) : rawA k a <:+ rawA k b := by
  rcases h with rfl | ⟨pre, x, x', r, rfl, rfl, hx⟩
  · exact List.nil_suffix
  · refine ⟨rawA k pre ++ stream k ((k - 3) * (x - x')), ?_⟩
    rw [rawA_append]
    simp only [rawA, List.flatMap_cons]
    rw [pl_cut hx.1 hx.2, stream_add_mul]
    simp only [List.append_assoc]

/-- What the simulation needs to know about the states: `R gs V l` says that the gap word `gs` is a
state with potential `V`, after which at most `l` pieces of perfect sections can follow. -/
structure Auto (p : P) where
  R : List Nat → Nat → Nat → Prop
  root : ∃ l, R [] (2 * p.cn) l
  lim : ∀ {gs : List Nat} {V l : Nat}, R gs V l → ∀ {L : List (List (List Nat))}, S.IsWChain p.k L →
    ∀ {ts : List (Nat × Nat)}, MatchesWord p.k ts L → ∀ n, rawA p.k gs ++ stream p.k n <:+: ts → n ≤ l
  small : ∀ {gs : List Nat} {V l : Nat}, R gs V l → l < (p.k - 3) * 32
  cap : ∀ {gs : List Nat} {V l : Nat}, R gs V l → V + 2 * p.cn * (l / (p.k - 3)) ≤ p.bn
  edge : ∀ {gs : List Nat} {V l : Nat}, R gs V l → ∀ c < 64, pl p.k c ≤ l →
    ∃ gs' V' l', R gs' V' l' ∧ SufA gs' (gs ++ [c]) ∧ V + 2 * p.cn * gn c ≤ V' + ls p.q c

/-- Potentials of the letters that end no section. -/
abbrev PotF := Nat → Option Int

/-- One of the `m` full pieces after the letter `a`, or the piece of deficit `d` after them, collides. -/
def BadP (k : Nat) (a : Nat × Nat × Nat) (m d : Nat) : Prop :=
  ∃ m' d', ((m' = m ∧ d' = d) ∨ (m' < m ∧ d' = 0)) ∧ ∃ i1 j1 j2,
    clash k (expandSym a.1 a.2.1 a.2.2 ++ List.replicate m' (0, 4)) d' i1 j1
      (expandSym a.1 a.2.1 a.2.2 ++ List.replicate m' (0, 4)).length j2 = true

/-- The first block of the piece after the letters `a` and `(m, d, t)` collides. -/
def BadSP (k : Nat) (a : Nat × Nat × Nat) (m d t : Nat) : Prop :=
  ∃ i1 j1, clash k (expandSym a.1 a.2.1 a.2.2 ++ expandSym m d t) (k - 2) i1 j1
      (expandSym a.1 a.2.1 a.2.2 ++ expandSym m d t).length 0 = true

section Chain
variable {k : Nat} (hk : 3 ≤ k) (hk15 : k ≤ 15) {L : List (List (List Nat))}
  (hchain : S.IsWChain k L) {ts : List (Nat × Nat)} (hmatch : MatchesWord k ts L)
include hk hk15 hchain hmatch

theorem badP_infix {a : Nat × Nat × Nat} {m d t : Nat} (hb : BadP k a m d)
    (hinf : expandSym a.1 a.2.1 a.2.2 ++ List.replicate m (0, 4) ++ [(d, t)] <:+: ts) : False := by
  obtain ⟨m', d', h, i1, j1, j2, hb⟩ := hb
  rcases h with ⟨rfl, rfl⟩ | ⟨hm', rfl⟩
  · exact infix_clash hk hk15 hchain hmatch hb hinf
  · refine infix_clash (t := 4) hk hk15 hchain hmatch hb (List.IsInfix.trans ?_ hinf)
    refine ⟨[], List.replicate (m - m' - 1) (0, 4) ++ [(d, t)], ?_⟩
    have : List.replicate m ((0 : Nat), (4 : Nat)) =
        List.replicate m' (0, 4) ++ [(0, 4)] ++ List.replicate (m - m' - 1) (0, 4) := by
      rw [← List.replicate_succ', ← List.replicate_add]
      congr 1; omega
    rw [this]; simp [List.append_assoc]

theorem badP_suffix {a : Nat × Nat × Nat} {m d : Nat} (hb : BadP k a m d)
    (hlast : ∀ h : ts.length < L.length, k - 1 - d ≤ (L[ts.length]).length)
    (hsuf : expandSym a.1 a.2.1 a.2.2 ++ List.replicate m (0, 4) <:+ ts) : False := by
  obtain ⟨m', d', h, i1, j1, j2, hb⟩ := hb
  rcases h with ⟨rfl, rfl⟩ | ⟨hm', rfl⟩
  · exact suffix_clash hk hk15 hchain hmatch hlast hb hsuf
  · refine infix_clash (t := 4) hk hk15 hchain hmatch hb (List.IsInfix.trans ?_ hsuf.isInfix)
    refine ⟨[], List.replicate (m - m' - 1) (0, 4), ?_⟩
    have : List.replicate m ((0 : Nat), (4 : Nat)) =
        List.replicate m' (0, 4) ++ [(0, 4)] ++ List.replicate (m - m' - 1) (0, 4) := by
      rw [← List.replicate_succ', ← List.replicate_add]
      congr 1; omega
    rw [this]; simp [List.append_assoc]

theorem badSP_infix {a : Nat × Nat × Nat} {m d t : Nat} (hb : BadSP k a m d t)
    (hinf : expandSym a.1 a.2.1 a.2.2 ++ expandSym m d t <:+: ts) : False := by
  obtain ⟨i1, j1, hb⟩ := hb
  obtain ⟨pre, post, rfl⟩ := hinf
  have h1 : MatchesWord k ((expandSym a.1 a.2.1 a.2.2 ++ expandSym m d t) ++ post) (L.drop pre.length) := by
    rw [List.append_assoc] at hmatch
    exact matchesWord_drop pre _ L hmatch
  have hc := hchain.infix (drop_infix pre.length L)
  refine not_of_clash hk hk15 hb hc (matchesWord_prefix _ post _ h1) fun h => ?_
  have := List.length_pos_of_ne_nil (hc.pieces_ne _ (List.getElem_mem h))
  omega
end Chain

/-- After the score `x` with flag `f`, the letter `(m, d, t)` is covered. -/
def StepP (p : P) (T : PotF) (x : Int) (f m d t : Nat) : Prop :=
  nxF f m d = 3 ∨ if isStd p.k m d t = true then x + w p m d ≤ 2 * (p.cn : Int)
    else ∃ y, T (ix p.k m d t (nxF f m d)) = some y ∧ x + w p m d ≤ y

/-- The last piece is covered. -/
def EndP (p : P) (x : Int) (f m d : Nat) : Prop := nxF f m d = 2 → x + w p m d ≤ (p.bn : Int)

/-- Every letter `(m, d, ·)` after the letter `a` with flag `f` and score at most `x` is covered. -/
def AfterP (p : P) (T : PotF) (a : Nat × Nat × Nat) (x : Int) (f : Nat) (std : Bool) (m d : Nat) : Prop :=
  BadP p.k a m d ∨
    ((∀ t < 5, (d = 0 ∧ t = 4) ∨ (std = true ∧ isStd p.k m d t = true) ∨ StepP p T x f m d t ∨
        BadSP p.k a m d t) ∧
      ((std = true ∧ d = 2 ∧ m ≤ p.k - 4) ∨ EndP p x f m d))

structure PairFacts (p : P) (T : PotF) : Prop where
  start_step : ∀ d < p.k - 1, ∀ t < 5, ¬ (d = 0 ∧ t = 4) → StepP p T (start p) 1 0 d t
  start_end : ∀ d < p.k - 1, EndP p (start p) 1 0 d
  after_std : ∀ m ≤ p.k - 4, ∀ m' < p.k - 2, ∀ d' < p.k - 1, AfterP p T (m, 2, 4) (p.bn : Int) 2 true m' d'
  after : ∀ m < p.k - 2, ∀ d < p.k - 1, ∀ t < 5, ¬ (d = 0 ∧ t = 4) → isStd p.k m d t = false →
    ∀ f < 3, ∀ x, T (ix p.k m d t f) = some x →
    ∀ m' < p.k - 2, ∀ d' < p.k - 1, AfterP p T (m, d, t) x f false m' d'
  w_perfect : w p (p.k - 4) 2 = 2 * (p.cn : Int)
  back : (p.bn : Int) + w p (p.k - 7) 2 ≤ 2 * (p.cn : Int)
  neg : w p (p.k - 5) 2 ≤ 0

theorem exp_append (a b : List (Nat × Nat × Nat)) :
    expandMacroList (a ++ b) = expandMacroList a ++ expandMacroList b := by
  simp [expandMacroList]

theorem exp_single (m d t : Nat) : expandMacroList [(m, d, t)] = expandSym m d t := by
  simp [expandMacroList]

/-- What is known after the letters `done`, with window flag `f` and score `sc`. -/
inductive Inv (p : P) (T : PotF) (D : Auto p) : List (Nat × Nat × Nat) → Nat → Int → Prop where
  | start : Inv p T D [] 1 (start p)
  | std {pre : List (Nat × Nat × Nat)} {m : Nat} {sc : Int} {V l z : Nat} {gs : List Nat} :
      m ≤ p.k - 4 → D.R gs V l →
      rawA p.k gs ++ stream p.k ((p.k - 3) * z + 1) <:+ expandMacroList (pre ++ [(m, 2, 4)]) →
      sc ≤ (V : Int) + 2 * (p.cn : Int) * (z : Int) →
      Inv p T D (pre ++ [(m, 2, 4)]) 2 sc
  | other {pre : List (Nat × Nat × Nat)} {m d t f : Nat} {sc x : Int} :
      m < p.k - 2 → d < p.k - 1 → t < 5 → ¬ (d = 0 ∧ t = 4) → isStd p.k m d t = false → f < 3 →
      T (ix p.k m d t f) = some x → sc ≤ x →
      Inv p T D (pre ++ [(m, d, t)]) f sc

theorem nxF_lt {f m d : Nat} (h : nxF f m d ≠ 3) : nxF f m d < 3 := by
  unfold nxF at h ⊢
  split at h
  · exact absurd rfl h
  · rename_i h1
    rw [ite_eq_right h1]
    dsimp only
    split_ifs <;> omega

theorem w_mono (p : P) {m m' : Nat} (h : m ≤ m') (d : Nat) : w p m d ≤ w p m' d := by
  unfold w
  have h1 : (m : Int) ≤ m' := by exact_mod_cast h
  have h2 : (0 : Int) ≤ 2 * (p.q : Int) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

/-- After a covered step the invariant holds. -/
theorem land {p : P} {T : PotF} {D : Auto p} (hk : 7 ≤ p.k)
    {done : List (Nat × Nat × Nat)} {f m d t : Nat} {x sc : Int}
    (hs : StepP p T x f m d t) (hsc : sc ≤ x) (hm : m < p.k - 2) (hd : d < p.k - 1) (ht : t < 5)
    (hdt : ¬ (d = 0 ∧ t = 4)) (hf : nxF f m d ≠ 3) :
    Inv p T D (done ++ [(m, d, t)]) (nxF f m d) (sc + w p m d) := by
  rcases hs with hs | hs
  · exact absurd hs hf
  by_cases hst : isStd p.k m d t = true
  · simp only [hst, ↓reduceIte] at hs
    obtain ⟨rfl, rfl, hm4⟩ := isStd_iff.mp hst
    have h2 : nxF f m 2 = 2 := by
      unfold nxF at hf ⊢
      split at hf
      · exact absurd rfl hf
      · rename_i h1; rw [ite_eq_right h1]; rfl
    rw [h2]
    obtain ⟨l0, hR⟩ := D.root
    refine Inv.std (z := 0) (gs := []) hm4 hR ?_ ?_
    · rw [exp_append, exp_single]
      refine ⟨expandMacroList done ++ List.replicate m (0, 4), ?_⟩
      simp [rawA, stream, expandSym]
    · push_cast; linarith
  · have hst' : isStd p.k m d t = false := by simpa using hst
    simp only [hst', Bool.false_eq_true, ↓reduceIte] at hs
    obtain ⟨y, hT, hs⟩ := hs
    exact Inv.other hm hd ht hdt hst' (nxF_lt hf) hT (by linarith)

theorem end_le {p : P} {f m d : Nat} {x sc : Int} (h : EndP p x f m d) (hf : nxF f m d = 2)
    (hsc : sc ≤ x) : sc + w p m d ≤ (p.bn : Int) := by
  have := h hf
  linarith

section Sim

variable {p : P} {T : PotF} {D : Auto p} (hP : PairFacts p T) (hk : 7 ≤ p.k)
  (hk15 : p.k ≤ 15) {L : List (List (List Nat))} (hchain : S.IsWChain p.k L) {ts : List (Nat × Nat)}
  (hmatch : MatchesWord p.k ts L)

include hP hk hk15 hchain hmatch

omit hP in
/-- After a section the score is at most `bn`. -/
theorem std_cap {V l z : Nat} {gs : List Nat} {sc : Int} (hu : D.R gs V l)
    (hinf : rawA p.k gs ++ stream p.k ((p.k - 3) * z + 1) <:+: ts)
    (hsc : sc ≤ (V : Int) + 2 * (p.cn : Int) * (z : Int)) : sc ≤ (p.bn : Int) := by
  have hl := D.lim hu hchain hmatch _ hinf
  have hz : z ≤ l / (p.k - 3) := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
  have hc := D.cap hu
  have h1 : 2 * p.cn * z ≤ 2 * p.cn * (l / (p.k - 3)) := Nat.mul_le_mul_left _ hz
  have h2 : ((V + 2 * p.cn * z : Nat) : Int) ≤ (p.bn : Int) := by exact_mod_cast (by omega)
  push_cast at h2
  linarith

theorem step {done : List (Nat × Nat × Nat)} {f m d t : Nat} {sc : Int} {tl : List (Nat × Nat)}
    (hinv : Inv p T D done f sc) (hts : ts = expandMacroList done ++ expandSym m d t ++ tl)
    (hm : m < p.k - 2) (hd : d < p.k - 1) (ht : t < 5) (hdt : ¬ (d = 0 ∧ t = 4)) (hf : nxF f m d ≠ 3) :
    Inv p T D (done ++ [(m, d, t)]) (nxF f m d) (sc + w p m d) := by
  cases hinv with
  | start =>
    have hm0 : m = 0 := by
      by_contra h
      apply hf
      unfold nxF
      have : Nat.ble 1 m = true := Nat.ble_eq.mpr (by omega)
      simp [this]
    subst hm0
    exact land hk (hP.start_step d hd t ht hdt) (le_refl _) hm hd ht hdt hf
  | @other pre m0 d0 t0 _ _ x hm0 hd0 ht0 hdt0 hst0 hf3 hT hsc =>
    have h2 := hP.after m0 hm0 d0 hd0 t0 ht0 hdt0 hst0 f hf3 x hT
    rw [exp_append, exp_single] at hts
    rcases h2 m hm d hd with h3 | ⟨h3, _⟩
    · refine False.elim (badP_infix (by omega) hk15 hchain hmatch h3 (t := t) ?_)
      exact ⟨expandMacroList pre, tl, by rw [hts]; simp [expandSym]⟩
    · rcases h3 t ht with h4 | h4 | h4 | h4
      · exact absurd h4 hdt
      · simp at h4
      · exact land hk h4 hsc hm hd ht hdt hf
      · refine False.elim (badSP_infix (by omega) hk15 hchain hmatch h4 ?_)
        exact ⟨expandMacroList pre, tl, by rw [hts]; simp⟩
  | @std pre m0 _ V l z gs hm0 hu hsuf hsc =>
    have hinf0 : ∀ l : List (Nat × Nat), l <+: expandSym m d t →
        rawA p.k gs ++ stream p.k ((p.k - 3) * z + 1) ++ l <:+: ts := by
      rintro l ⟨l', hl'⟩
      obtain ⟨y, hy⟩ := hsuf
      refine ⟨y, l' ++ tl, ?_⟩
      rw [hts, ← hy, ← hl']; simp [List.append_assoc]
    have hcap := std_cap hk hk15 hchain hmatch hu (by simpa using hinf0 [] List.nil_prefix) hsc
    by_cases hst : isStd p.k m d t = true
    · obtain ⟨rfl, rfl, hm4⟩ := isStd_iff.mp hst
      have h2 : nxF 2 m 2 = 2 := by unfold nxF; simp
      rw [h2]
      have hq : (0 : Int) ≤ (p.q : Int) := Int.natCast_nonneg _
      have hk4 : ((p.k - 4 : Nat) : Int) = (p.k : Int) - 4 := by omega
      by_cases h4 : m = p.k - 4
      · -- one more perfect section
        refine Inv.std (z := z + 1) (gs := gs) hm4 hu ?_ ?_
        · obtain ⟨y, hy⟩ := hsuf
          refine ⟨y, ?_⟩
          rw [exp_append (pre ++ [(m0, 2, 4)]), ← hy, exp_single, expandSym, h4]
          have h5 := stream_full p.k z (p.k - 4) (le_refl _) (by omega)
          have h6 : (p.k - 3) * z + 1 + (p.k - 4) = (p.k - 3) * (z + 1) := by
            rw [Nat.mul_succ]; omega
          rw [h6] at h5
          rw [← stream_door, ← h5]; simp [List.append_assoc]
        · have h5 := hP.w_perfect
          rw [h4, h5]; push_cast; linarith
      · by_cases h5 : m = p.k - 5 ∨ m = p.k - 6
        · -- a section that lost one or two pieces closes the gap
          have hsw0 : stream p.k ((p.k - 3) * z + 1) ++ List.replicate m (0, 4) =
              stream p.k ((p.k - 3) * z + 1 + m) := stream_full p.k z m (by omega) (by omega)
          have hlim := D.lim hu hchain hmatch
            ((p.k - 3) * z + 1 + m) (by
              rw [← hsw0, ← List.append_assoc]
              exact hinf0 _ ⟨[(2, 4)], rfl⟩)
          have hz : z < 32 := by
            have h6 := D.small hu
            by_contra h7
            have := Nat.mul_le_mul_left (p.k - 3) (show 32 ≤ z by omega)
            omega
          obtain ⟨c, hc64, hpl, hgn, hls⟩ : ∃ c < 64, pl p.k c = (p.k - 3) * z + 1 + m ∧ gn c = z + 1 ∧
              w p m 2 = 2 * (p.cn : Int) - (ls p.q c : Int) := by
            have h7 := hP.w_perfect
            unfold w at h7 ⊢
            rcases h5 with h5 | h5
            · refine ⟨z, by omega, ?_, gn_lt hz, ?_⟩
              · rw [pl_lt hz]; omega
              · have h8 : ((m : Nat) : Int) = ((p.k - 4 : Nat) : Int) - 1 := by omega
                rw [ls_lt hz, h8]; generalize ((p.k - 4 : Nat) : Int) = X at h7 ⊢; push_cast at h7 ⊢; linarith
            · have hz' : ¬ z + 32 < 32 := by omega
              refine ⟨z + 32, by omega, ?_, ?_, ?_⟩
              · rw [pl_ge hz', Nat.add_sub_cancel]; omega
              · rw [gn_ge hz']; omega
              · have h8 : ((m : Nat) : Int) = ((p.k - 4 : Nat) : Int) - 2 := by omega
                rw [ls_ge hz', h8]; generalize ((p.k - 4 : Nat) : Int) = X at h7 ⊢; push_cast at h7 ⊢; linarith
          have hsw : stream p.k ((p.k - 3) * z + 1) ++ List.replicate m (0, 4) = stream p.k (pl p.k c) := by
            rw [hsw0, hpl]
          obtain ⟨gs', V', l', hu', hgs', he⟩ := D.edge hu c hc64 (by omega)
          refine Inv.std (z := 0) (gs := gs') hm4 hu' ?_ ?_
          · obtain ⟨y, hy⟩ := hsuf
            obtain ⟨y', hy'⟩ := hgs'.raw (k := p.k)
            refine ⟨y ++ y', ?_⟩
            rw [exp_append (pre ++ [(m0, 2, 4)]), ← hy, exp_single, expandSym]
            rw [rawA_append, rawA_single] at hy'
            calc y ++ y' ++ (rawA p.k gs' ++ stream p.k ((p.k - 3) * 0 + 1))
                = y ++ (y' ++ rawA p.k gs') ++ [(2, 4)] := by simp [stream, List.append_assoc]
              _ = y ++ (rawA p.k gs ++ (stream p.k ((p.k - 3) * z + 1) ++ List.replicate m (0, 4)))
                    ++ [(2, 4)] := by rw [hy', hsw]
              _ = _ := by simp [List.append_assoc]
          · rw [hgn] at he
            have h9 : ((V + 2 * p.cn * (z + 1) : Nat) : Int) ≤ ((V' + ls p.q c : Nat) : Int) := by exact_mod_cast he
            push_cast at h9 ⊢
            rw [hls]; linarith
        · -- three or more pieces lost
          obtain ⟨l0, hR⟩ := D.root
          refine Inv.std (z := 0) (gs := []) hm4 hR ?_ ?_
          · rw [exp_append (pre ++ [(m0, 2, 4)]), exp_single]
            refine ⟨expandMacroList (pre ++ [(m0, 2, 4)]) ++ List.replicate m (0, 4), ?_⟩
            simp [rawA, stream, expandSym]
          · have h6 := w_mono p (show m ≤ p.k - 7 by omega) 2
            have h7 := hP.back
            push_cast; linarith
    · have h1 := hP.after_std m0 hm0
      rw [exp_append, exp_single] at hts
      rcases h1 m hm d hd with h3 | ⟨h3, _⟩
      · refine False.elim (badP_infix (by omega) hk15 hchain hmatch h3 (t := t) ?_)
        exact ⟨expandMacroList pre, tl, by rw [hts]; simp [expandSym]⟩
      · rcases h3 t ht with h4 | h4 | h4 | h4
        · exact absurd h4 hdt
        · exact absurd h4.2 hst
        · exact land hk h4 hcap hm hd ht hdt hf
        · refine False.elim (badSP_infix (by omega) hk15 hchain hmatch h4 ?_)
          exact ⟨expandMacroList pre, tl, by rw [hts]; simp⟩

theorem finish {done : List (Nat × Nat × Nat)} {f m d : Nat} {sc : Int}
    (hinv : Inv p T D done f sc) (hts : ts = expandMacroList done ++ List.replicate m (0, 4))
    (hlast : ∀ h : ts.length < L.length, p.k - 1 - d ≤ (L[ts.length]).length)
    (hm : m < p.k - 2) (hd : d < p.k - 1) (hf : nxF f m d = 2) :
    sc + w p m d ≤ (p.bn : Int) := by
  cases hinv with
  | start =>
    have hm0 : m = 0 := by
      by_contra h
      unfold nxF at hf
      have : Nat.ble 1 m = true := Nat.ble_eq.mpr (by omega)
      simp [this] at hf
    subst hm0
    exact end_le (hP.start_end d hd) hf (le_refl _)
  | @other pre m0 d0 t0 _ _ x hm0 hd0 ht0 hdt0 hst0 hf3 hT hsc =>
    have h2 := hP.after m0 hm0 d0 hd0 t0 ht0 hdt0 hst0 f hf3 x hT
    rw [exp_append, exp_single] at hts
    rcases h2 m hm d hd with h3 | ⟨_, h3⟩
    · refine False.elim (badP_suffix (by omega) hk15 hchain hmatch h3 hlast ?_)
      exact ⟨expandMacroList pre, by rw [hts]; simp⟩
    · rcases h3 with h3 | h3
      · simp at h3
      · exact end_le h3 hf hsc
  | @std pre m0 _ V l z gs hm0 hu hsuf hsc =>
    have hsuf' : rawA p.k gs ++ stream p.k ((p.k - 3) * z + 1) ++ List.replicate m (0, 4) <:+ ts := by
      obtain ⟨y, hy⟩ := hsuf
      exact ⟨y, by rw [hts, ← hy]; simp [List.append_assoc]⟩
    have hcap := std_cap hk hk15 hchain hmatch hu
      ((List.prefix_append _ _).isInfix.trans hsuf'.isInfix) hsc
    have h1 := hP.after_std m0 hm0
    rcases h1 m hm d hd with h3 | ⟨_, h3⟩
    · rw [exp_append, exp_single] at hts
      refine False.elim (badP_suffix (by omega) hk15 hchain hmatch h3 hlast ?_)
      exact ⟨expandMacroList pre, by rw [hts]; simp⟩
    · rcases h3 with ⟨_, rfl, hm4⟩ | h3
      · by_cases h4 : m = p.k - 4
        · have h5 := stream_full p.k z (p.k - 4) (le_refl _) (by omega)
          have h6 : (p.k - 3) * z + 1 + (p.k - 4) = (p.k - 3) * (z + 1) := by
            rw [Nat.mul_succ]; omega
          rw [h6] at h5
          rw [List.append_assoc, h4, h5] at hsuf'
          have hl := D.lim hu hchain hmatch _ hsuf'.isInfix
          have hz : z + 1 ≤ l / (p.k - 3) :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
          have hc := D.cap hu
          have h7 : 2 * p.cn * (z + 1) ≤ 2 * p.cn * (l / (p.k - 3)) := Nat.mul_le_mul_left _ hz
          have h8 : ((V + 2 * p.cn * (z + 1) : Nat) : Int) ≤ (p.bn : Int) := by exact_mod_cast (by omega)
          push_cast at h8
          rw [h4, hP.w_perfect]; linarith
        · have h5 := w_mono p (show m ≤ p.k - 5 by omega) 2
          have h6 := hP.neg
          linarith
      · exact end_le h3 hf hcap

end Sim

theorem nextF_some {f m d nf : Nat} (h : nextF f m d = some nf) : nxF f m d = nf ∧ nxF f m d ≠ 3 := by
  rw [nextF_eq] at h
  split at h
  · cases h
  · rename_i h1; exact ⟨Option.some.inj h, h1⟩

/-- Reading the letters `rem` one by one. -/
theorem simulate {p : P} {T : PotF} {D : Auto p} (hP : PairFacts p T) (hk : 7 ≤ p.k)
    (hk15 : p.k ≤ 15) (hcol : wordCollides p.k (List.replicate (p.k - 2) (0, 4)) = true)
    {L : List (List (List Nat))} (hchain : S.IsWChain p.k L) {ts : List (Nat × Nat)}
    (hmatch : MatchesWord p.k ts L) :
    ∀ (rem done : List (Nat × Nat × Nat)) (tl : List (Nat × Nat)) (f : Nat) (sc : Int),
      ts = expandMacroList done ++ expandMacroList rem ++ tl →
      (∀ x ∈ rem, ¬ (x.2.1 = 0 ∧ x.2.2 = 4) ∧ x.2.2 < 5) →
      Inv p T D done f sc →
      ∀ f_end, walkF f ((expandMacroList rem).map Prod.fst) = some f_end →
      Inv p T D (done ++ rem) f_end
        (sc + 2 * (p.q : Int) * ((expandMacroList rem).length : Int) -
          (p.A : Int) * (((expandMacroList rem).map Prod.fst).sum : Int))
  | [], done, _, f, sc, _, _, hinv, f_end, hwalk => by
    simp only [expandMacroList, List.flatMap_nil, List.map_nil, walkF, Option.some.injEq] at hwalk
    subst hwalk
    simpa [expandMacroList] using hinv
  | (m, d, t) :: rest, done, tl, f, sc, hts, hp, hinv, f_end, hwalk => by
    have hcur := hp (m, d, t) List.mem_cons_self
    have hexp : expandMacroList ((m, d, t) :: rest) = expandSym m d t ++ expandMacroList rest := by
      simp [expandMacroList]
    have hmap : (expandSym m d t).map Prod.fst = List.replicate m 0 ++ [d] := by
      simp [expandSym, List.map_replicate]
    rw [hexp, List.map_append, hmap, walkF_append, walkF_expandSym] at hwalk
    cases hnf : nextF f m d with
    | none => rw [hnf] at hwalk; cases hwalk
    | some nf =>
      rw [hnf] at hwalk
      obtain ⟨h1, h2⟩ := nextF_some hnf
      have hts1 : ts = expandMacroList done ++ expandSym m d t ++ (expandMacroList rest ++ tl) := by
        rw [hts, hexp]; simp [List.append_assoc]
      have hm : m ≤ p.k - 3 := by
        refine m_le_of_no_km2 (by omega) hk15 hchain hmatch hcol
          ⟨expandMacroList done, [(d, t)] ++ (expandMacroList rest ++ tl), ?_⟩
        rw [hts1]; simp [expandSym, List.append_assoc]
      have hd : d < p.k - 1 := by
        have hi : (expandMacroList done).length + m < ts.length := by
          rw [hts1]; simp [expandSym]
        obtain ⟨hL, hlen⟩ := matchesWord_piece_len ts L _ hchain hmatch hi
        have hpos := List.length_pos_of_ne_nil (hchain.pieces_ne _ (List.getElem_mem hL))
        have hget : ts.getD ((expandMacroList done).length + m) (0, 0) = (d, t) := by
          rw [hts1, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
          simp [expandSym]
        rw [hget] at hlen
        simp only at hlen
        omega
      have hstep := step hP hk hk15 hchain hmatch hinv hts1 (by omega) hd hcur.2 hcur.1 h2
      rw [h1] at hstep
      have hts2 : ts = expandMacroList (done ++ [(m, d, t)]) ++ expandMacroList rest ++ tl := by
        rw [hts1, exp_append, exp_single]; simp [List.append_assoc]
      have hfin := simulate hP hk hk15 hcol hchain hmatch rest (done ++ [(m, d, t)]) tl nf _ hts2
        (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hstep f_end hwalk
      have hsc : sc + w p m d + 2 * (p.q : Int) * ((expandMacroList rest).length : Int) -
          (p.A : Int) * (((expandMacroList rest).map Prod.fst).sum : Int) =
          sc + 2 * (p.q : Int) * ((expandMacroList ((m, d, t) :: rest)).length : Int) -
          (p.A : Int) * (((expandMacroList ((m, d, t) :: rest)).map Prod.fst).sum : Int) := by
        have h3 : (expandMacroList ((m, d, t) :: rest)).length = m + 1 + (expandMacroList rest).length := by
          rw [hexp]; simp [expandSym]; omega
        have h4 : ((expandMacroList ((m, d, t) :: rest)).map Prod.fst).sum =
            d + ((expandMacroList rest).map Prod.fst).sum := by
          rw [hexp, List.map_append, hmap]; simp
        rw [h3, h4]; unfold w; push_cast; ring
      rw [hsc] at hfin
      simpa [List.append_assoc] using hfin

/-- The window bound for every chain, from a successful check. -/
theorem wstatement_of_auto {p : P} {T : PotF} (D : Auto p) (hP : PairFacts p T) (hk : 7 ≤ p.k) (hk15 : p.k ≤ 15)
    (hc : p.cn ≤ p.q * (p.k - 5)) (hcol : wordCollides p.k (List.replicate (p.k - 2) (0, 4)) = true) :
    S.WStatement p.k p.cn p.bn p.q := by
  intro L hchain hwin
  have hLne : L ≠ [] := by
    obtain ⟨x, rest, hne, _⟩ := hwin.first_partial
    intro h0; rw [h0] at hne; simp [S.wdef] at hne
  obtain ⟨ts, d_last, hwdef, ht5, hmatch⟩ := extract_transitions (by omega) hk15 L hLne hchain
  have hwalk := walkF_isWindow hwin
  -- the last piece
  have hlenL : L.length = ts.length + 1 := by
    have h1 : (S.wdef p.k L).length = L.length := by simp [S.wdef]
    rw [← h1, hwdef]; simp
  have hdl : d_last = p.k - 1 - (L[ts.length]'(by omega)).length := by
    have h1 : (S.wdef p.k L)[ts.length]? = some d_last := by rw [hwdef]; simp
    have h2 : (S.wdef p.k L)[ts.length]? = some (p.k - 1 - (L[ts.length]'(by omega)).length) := by
      simp [S.wdef, List.getElem?_eq_getElem (show ts.length < L.length by omega)]
    rw [h1] at h2; exact Option.some.inj h2
  have hlast_ne := List.length_pos_of_ne_nil
    (hchain.pieces_ne _ (List.getElem_mem (show ts.length < L.length by omega)))
  have hlast_le := hchain.size_le _ (List.getElem_mem (show ts.length < L.length by omega))
  cases hsp : splitMacroAux 0 ts with
  | mk ms mt =>
    have hts : ts = expandMacroList ms ++ List.replicate mt (0, 4) := by
      have h1 := splitMacroAux_expand 0 ts
      rw [hsp] at h1; simpa using h1
    have hms : ∀ x ∈ ms, ¬ (x.2.1 = 0 ∧ x.2.2 = 4) ∧ x.2.2 < 5 := by
      have h1 := splitMacroAux_props 0 ts ht5
      rw [hsp] at h1; exact h1
    have hmap : (List.replicate mt ((0 : Nat), (4 : Nat))).map Prod.fst = List.replicate mt 0 := by simp
    rw [hwdef, hts, List.map_append, hmap, List.append_assoc, walkF_append] at hwalk
    cases hwf : walkF 1 ((expandMacroList ms).map Prod.fst) with
    | none => rw [hwf] at hwalk; cases hwalk
    | some f_end =>
      rw [hwf] at hwalk
      simp only [walkF_expandSym] at hwalk
      have hsim := simulate (D := D) hP hk hk15 hcol hchain hmatch ms [] (List.replicate mt (0, 4)) 1 (start p)
        (by simpa [expandMacroList] using hts) hms .start f_end hwf
      have hmt : mt ≤ p.k - 3 :=
        m_le_of_no_km2 (by omega) hk15 hchain hmatch hcol ⟨expandMacroList ms, [], by rw [hts]; simp⟩
      have hfin := finish hP hk hk15 hchain hmatch (d := d_last) hsim (by simpa using hts)
        (fun _ => by omega) (by omega) (by omega) (nextF_some hwalk).1
      have hlen : (S.wdef p.k L).length = (expandMacroList ms).length + mt + 1 := by
        rw [hwdef]; simp [hts]; omega
      have hsum : (S.wdef p.k L).sum = ((expandMacroList ms).map Prod.fst).sum + d_last := by
        rw [hwdef, hts, List.map_append, hmap]; simp
      unfold ChainC.WindowBound
      have hle : p.cn ≤ p.q * (p.k - 3) := hc.trans (Nat.mul_le_mul_left _ (by omega))
      have hA : (p.A : Int) = (p.q : Int) * ((p.k - 3 : Nat) : Int) - (p.cn : Int) := by
        unfold P.A; rw [Nat.cast_sub hle]; push_cast; ring
      have hk4 : ((p.k - 4 : Nat) : Int) = (p.k : Int) - 4 := by omega
      unfold w start at hfin
      rw [hA] at hfin
      have hnat : ((p.q * (2 * (S.wdef p.k L).length + 2 * (p.k - 4)) + p.cn * (S.wdef p.k L).sum : Nat) : Int) ≤
          ((p.q * ((p.k - 3) * (S.wdef p.k L).sum) + p.bn : Nat) : Int) := by
        rw [hlen, hsum]
        push_cast [hk4] at hfin ⊢
        linarith
      exact_mod_cast hnat

/-- The bound of Theorem C from a successful run. -/
theorem covers_length_ge_of_auto {p : P} {T : PotF} (D : Auto p) (hP : PairFacts p T) (hk : 7 ≤ p.k)
    (hk15 : p.k ≤ 15) (hc : p.cn ≤ p.q * (p.k - 5))
    (hcol : wordCollides p.k (List.replicate (p.k - 2) (0, 4)) = true)
    (hcond : ConditionsC p.k p.cn p.bn p.q) :
    ∀ w : List (Fin p.k), Covers w → boundC p.k p.cn p.bn p.q ≤ w.length :=
  covers_length_ge_boundC_of_model (by omega) hcond
    (modelStatement_of_wstatement (wstatement_of_auto D hP hk hk15 hc hcol))

end SuperpermLowerBounds.Tropic.GapA
