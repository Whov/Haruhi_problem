import GapAuto
import GapPack
import GapAct

/-!
# A certificate made of repeats

The states are the beginnings of the *forbidden gap words*. A state of word `i` after `j` letters
is `(i, j)`; after the whole word a collision limits what can follow. Long stretches of one word
repeat stretches of another word, with the same next letters, limits and scores, so they are
compared all at once as large numbers (`GapPack`); only the ends of the stretches are looked at one by one.
-/

namespace SuperpermLowerBounds.Tropic.GapA

open Hunter PreimageChain SuperpermutationBounds S ChainC
open GapEval Gap GapPack

/-- The data. For the word `i`: `st i` is its first state, `len i` its length, and `C i`, `E i`, `V i`,
`Q i` are the packed letters, marks of the letters that lost two pieces, potentials and `256 * score + limit` of its states. -/
structure Dat where
  nC : Nat
  RL : Nat
  st : Nat → Nat
  len : Nat → Nat
  C : Nat → Nat
  E : Nat → Nat
  V : Nat → Nat
  Q : Nat → Nat

namespace Dat
variable (D : Dat)
def c (i j : Nat) : Nat := fld (D.C i) j
def v (i j : Nat) : Nat := fld (D.V i) j
def lim (i j : Nat) : Nat := fld (D.Q i) j % 256
def s (i j : Nat) : Nat := fld (D.Q i) j / 256
def word (i j : Nat) : List Nat := (List.range j).map (D.c i)
def ok (i j : Nat) : Prop := i < D.nC ∧ D.st i ≤ j ∧ j ≤ D.len i
/-- The order of the induction. -/
def rk (i j : Nat) : Nat := (j * 2 ^ 40 + D.c i 0) * D.nC + i
end Dat

theorem word_succ (D : Dat) (i j : Nat) : D.word i (j + 1) = D.word i j ++ [D.c i j] := by
  simp [Dat.word, List.range_succ]

theorem word_zero (D : Dat) (i : Nat) : D.word i 0 = [] := rfl

/-- At most `l` pieces of perfect sections can follow the gap word `gs`. -/
def LimOk (k : Nat) (gs : List Nat) (l : Nat) : Prop :=
  ∀ L : List (List (List Nat)), S.IsWChain k L → ∀ ts : List (Nat × Nat), MatchesWord k ts L →
    ∀ n, rawA k gs ++ stream k n <:+: ts → n ≤ l

theorem LimOk.suf {k : Nat} {a b : List Nat} {l : Nat} (h : LimOk k a l) (hs : SufA a b) : LimOk k b l := by
  intro L hc ts hm n hinf
  obtain ⟨x, hx⟩ := hs.raw (k := k)
  exact h L hc ts hm n (List.IsInfix.trans ⟨x, [], by rw [← hx]; simp⟩ hinf)

/-- After `gs` and a gap `g`, with score `x`, there is a state. -/
def Tgt (p : P) (D : Dat) (gs : List Nat) (g x : Nat) : Prop :=
  x + 2 * p.cn * gn g ≤ 2 * p.cn + ls p.q g ∨
    ∃ i j, D.ok i j ∧ SufA (D.word i j) (gs ++ [g]) ∧ x + 2 * p.cn * gn g ≤ D.v i j + ls p.q g

/-- The letter `c` can follow when at most `l` pieces can. -/
def Fits (k l c : Nat) : Prop := c < 64 ∧ pl k c ≤ l

/-- What is known of one state. -/
inductive NF (p : P) (D : Dat) (i j : Nat) : Prop where
  | rep (i' j' : Nat) : D.ok i' j' → SufA (D.word i' j') (D.word i j) → D.rk i' j' < D.rk i j → j < D.len i →
      j' < D.len i' → D.c i' j' = D.c i j → fld (D.Q i) j = fld (D.Q i') j' → NF p D i j
  | one : (LimOk p.k (D.word i j) (D.lim i j) ∨
        ∃ i' j', D.ok i' j' ∧ SufA (D.word i' j') (D.word i j) ∧ D.rk i' j' < D.rk i j ∧ D.lim i j = D.lim i' j') →
      D.s i j + 2 * p.cn * (D.lim i j / (p.k - 3)) ≤ p.bn →
      (∀ g, Fits p.k (D.lim i j) g → (j < D.len i ∧ g = D.c i j) ∨ Tgt p D (D.word i j) g (D.s i j) ∨
        ∃ i' j', D.ok i' j' ∧ SufA (D.word i' j') (D.word i j) ∧ D.rk i' j' < D.rk i j ∧
          (j' < D.len i' → g ≠ D.c i' j') ∧ D.s i j ≤ D.s i' j' ∧ D.lim i j ≤ D.lim i' j') → NF p D i j

structure Facts (p : P) (D : Dat) : Prop where
  hk : 11 ≤ p.k
  nf : ∀ i j, D.ok i j → NF p D i j
  step : ∀ i j, D.ok i j → j < D.len i → D.v i j + 2 * p.cn * gn (D.c i j) ≤ D.v i (j + 1) + ls p.q (D.c i j)
  vs : ∀ i j, D.ok i j → D.v i j ≤ D.s i j
  rlim : LimOk p.k [] D.RL
  rl : D.RL < 256
  rcap : 2 * p.cn + 2 * p.cn * (D.RL / (p.k - 3)) ≤ p.bn
  redge : ∀ g, Fits p.k D.RL g → Tgt p D [] g (2 * p.cn)

theorem Tgt.mono {p : P} {D : Dat} {a b : List Nat} {g x y : Nat} (h : Tgt p D a g x) (hs : SufA a b)
    (hxy : y ≤ x) : Tgt p D b g y := by
  rcases h with h | ⟨i, j, h1, h2, h3⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨i, j, h1, h2.trans (hs.append g), by omega⟩

/-- The score of a state is good for every next gap but its own next letter. -/
theorem Facts.good {p : P} {D : Dat} (F : Facts p D) : ∀ (N i j : Nat), D.rk i j ≤ N → D.ok i j →
    LimOk p.k (D.word i j) (D.lim i j) ∧ D.s i j + 2 * p.cn * (D.lim i j / (p.k - 3)) ≤ p.bn ∧
    ∀ g, Fits p.k (D.lim i j) g → (j < D.len i ∧ g = D.c i j) ∨ Tgt p D (D.word i j) g (D.s i j) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro i j hN hok
    cases F.nf i j hok with
    | rep i' j' h1 h2 h3 h4 h5 h6 h7 =>
      obtain ⟨a, b, c⟩ := ih (D.rk i' j') (by omega) i' j' (le_refl _) h1
      have e1 : D.lim i j = D.lim i' j' := by unfold Dat.lim; rw [h7]
      have e2 : D.s i j = D.s i' j' := by unfold Dat.s; rw [h7]
      rw [e1, e2]
      refine ⟨LimOk.suf a h2, b, fun g hg => ?_⟩
      rcases c g hg with ⟨_, h⟩ | h
      · exact Or.inl ⟨h4, by rw [h, h6]⟩
      · exact Or.inr (h.mono h2 (le_refl _))
    | one h1 h2 h3 =>
      refine ⟨?_, h2, fun g hg => ?_⟩
      · rcases h1 with h1 | ⟨i', j', a, b, c, d⟩
        · exact h1
        · rw [d]; exact LimOk.suf (ih (D.rk i' j') (by omega) i' j' (le_refl _) a).1 b
      · rcases h3 g hg with h | h | ⟨i', j', a, b, c, d, e, f⟩
        · exact Or.inl h
        · exact Or.inr h
        · obtain ⟨_, _, c'⟩ := ih (D.rk i' j') (by omega) i' j' (le_refl _) a
          have hg' : Fits p.k (D.lim i' j') g := ⟨hg.1, hg.2.trans f⟩
          rcases c' g hg' with ⟨x, y⟩ | h
          · exact absurd y (d x)
          · exact Or.inr (h.mono b e)

/-- The states as an abstract automaton. -/
def Facts.auto {p : P} {D : Dat} (F : Facts p D) : Auto p where
  R gs V l := (gs = [] ∧ V = 2 * p.cn ∧ l = D.RL) ∨
    ∃ i j, D.ok i j ∧ gs = D.word i j ∧ V = D.v i j ∧ l = D.lim i j
  root := ⟨D.RL, Or.inl ⟨rfl, rfl, rfl⟩⟩
  lim := by
    intro gs V l h L hc ts hm n hinf
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl, rfl⟩
    · exact F.rlim L hc ts hm n hinf
    · exact (F.good _ i j (le_refl _) h).1 L hc ts hm n hinf
  small := by
    intro gs V l h
    have h1 := Nat.mul_le_mul_right 32 (show 8 ≤ p.k - 3 by have := F.hk; omega)
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl, rfl⟩
    · exact lt_of_lt_of_le F.rl h1
    · exact lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) h1
  cap := by
    intro gs V l h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl, rfl⟩
    · exact F.rcap
    · have := (F.good _ i j (le_refl _) h).2.1
      have := F.vs i j h
      omega
  edge := by
    have hk := F.hk
    have conv : ∀ gs g x, Tgt p D gs g x → ∃ gs' V' l', ((gs' = [] ∧ V' = 2 * p.cn ∧ l' = D.RL) ∨
        ∃ i j, D.ok i j ∧ gs' = D.word i j ∧ V' = D.v i j ∧ l' = D.lim i j) ∧ SufA gs' (gs ++ [g]) ∧
        x + 2 * p.cn * gn g ≤ V' + ls p.q g := by
      intro gs g x h
      rcases h with h | ⟨i, j, h1, h2, h3⟩
      · exact ⟨[], _, _, Or.inl ⟨rfl, rfl, rfl⟩, Or.inl rfl, h⟩
      · exact ⟨_, _, _, Or.inr ⟨i, j, h1, rfl, rfl, rfl⟩, h2, h3⟩
    intro gs V l h g hc hg
    have hg' : Fits p.k l g := ⟨hc, hg⟩
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl, rfl⟩
    · exact conv _ _ _ (F.redge g hg')
    · rcases (F.good _ i j (le_refl _) h).2.2 g hg' with ⟨h1, h2⟩ | h1
      · subst h2
        refine ⟨D.word i (j + 1), D.v i (j + 1), D.lim i (j + 1), Or.inr ⟨i, j + 1, ⟨h.1, ?_, h1⟩, rfl, rfl, rfl⟩, ?_, F.step i j h h1⟩
        · have := h.2.1; omega
        · rw [word_succ]; exact SufA.refl _
      · exact conv _ _ _ (h1.mono (SufA.refl _) (F.vs i j h))

/-! ### The check -/

/-- A gap `g` and the state after it. -/
structure Tg where
  g : Nat
  i : Nat
  j : Nat

/-- A stretch of `m + 1` states. The first `m` repeat the states from `(i, j)` on; the last is
checked by itself: the gaps in `l` have their own targets, the others go where they go from the
state that is repeated, if `via` holds. -/
structure Pc where
  m : Nat
  i : Nat
  j : Nat
  via : Bool
  l : List Tg

section Check
variable (p : P) (D : Dat)

def okB (i j : Nat) : Bool := Nat.blt i D.nC && (Nat.ble (D.st i) j && Nat.ble j (D.len i))

/-- The gap `c` can be cut to `c'`. -/
def cutB (c' c : Nat) : Bool := Nat.ble c' c && (Nat.blt c 32 || Nat.ble 32 c')

/-- `SufA (word i' j') (word i j)`. -/
def sufB (i' j' i j : Nat) : Bool :=
  Nat.beq j' 0 || (Nat.ble j' j && (cutB (fld (D.C i') 0) (fld (D.C i) (j - j')) &&
    Nat.beq (slice (D.C i') 1 (j' - 1)) (slice (D.C i) (j - j' + 1) (j' - 1))))

def rkB (i' j' i j : Nat) : Bool :=
  Nat.blt j' j || (Nat.beq j' j && (Nat.blt (fld (D.C i') 0) (fld (D.C i) 0) ||
    (Nat.beq (fld (D.C i') 0) (fld (D.C i) 0) && Nat.blt i' i)))

def tgB (i j x : Nat) (t : Tg) : Bool :=
  okB D t.i t.j && (Nat.blt 0 t.j &&
    ((bif Nat.beq t.j 1 then cutB (fld (D.C t.i) 0) t.g
      else Nat.beq (fld (D.C t.i) (t.j - 1)) t.g && sufB D t.i (t.j - 1) i j) &&
    Nat.ble (x + 2 * p.cn * gn t.g) (fld (D.V t.i) t.j + ls p.q t.g)))

/-- The gap `g` after the state `(i, j)`. -/
def gapB (i j x : Nat) (via : Bool) (l : List Tg) (nx nx' g : Nat) : Bool :=
  Nat.beq (g + 1) nx || (Nat.ble (x + 2 * p.cn * gn g) (2 * p.cn + ls p.q g) ||
    ((via && !(Nat.beq (g + 1) nx')) || l.any fun t => Nat.beq t.g g && tgB p D i j x t))

/-- `f c` for every letter `c` that fits. -/
def fitsB (k L : Nat) (f : Nat → Bool) : Bool :=
  allBelow f ((L + 1) / (k - 3)) && allBelow (fun g => f (g + 32)) ((L + 2) / (k - 3))

/-- The last state of a stretch. `own i j` says that the limit was checked by a collision. -/
def lastB (i j : Nat) (r : Pc) : Bool :=
  let q := fld (D.Q i) j
  let e' := r.j + r.m
  let q' := bif Nat.beq e' 0 then D.RL else fld (D.Q r.i) e'
  let L := q % 256
  let x := q / 256
  (Nat.beq j (D.len i) || Nat.beq L (q' % 256)) &&
  (Nat.ble (x + 2 * p.cn * (L / (p.k - 3))) p.bn &&
  ((!r.via || (Nat.ble x (q' / 256) && Nat.ble L (q' % 256))) &&
  fitsB p.k L (gapB p D i j x r.via r.l (bif Nat.blt j (D.len i) then fld (D.C i) j + 1 else 0)
    (bif Nat.blt e' (D.len r.i) then fld (D.C r.i) e' + 1 else 0))))

/-- A stretch whose first state is `(i, a)`. With `r.j = 0` it is one state, compared with the start. -/
def pcB (i a : Nat) (r : Pc) : Bool :=
  bif Nat.beq r.j 0 then Nat.beq r.m 0 && (!r.via && lastB p D i a r) else
  okB D r.i r.j && (Nat.ble (r.j + r.m) (D.len r.i) && (rkB D r.i r.j i a &&
    (sufB D r.i (r.j + r.m) i (a + r.m) && (Nat.beq (slice (D.Q i) a r.m) (slice (D.Q r.i) r.j r.m) &&
      lastB p D i (a + r.m) r))))

/-- The stretches cover all states of the word `i` from `a` on. -/
noncomputable def pcsB (i : Nat) (a : Nat) (l : List Pc) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun a => Nat.beq a (D.len i + 1))
    (fun r _ ih a => Nat.ble (a + r.m) (D.len i) && (pcB p D i a r && force (a + r.m + 1) ih)) l a

/-- Potentials along the word `i`. -/
def rowB (i : Nat) : Bool :=
  let m := D.len i - D.st i
  let V := D.V i
  let a := D.st i
  Nat.blt 0 a && (Nat.ble a (D.len i) &&
  (small 31 (m + 1) (slice V a (m + 1)) && (small 6 m (slice (D.C i) a m) &&
  (leAll (m + 1) (256 * slice V a (m + 1)) (slice (D.Q i) a (m + 1)) &&
  (small 1 m (slice (D.E i) a m) && (leAll m (32 * slice (D.E i) a m) (slice (D.C i) a m) &&
  leAll m (slice V a m + 2 * p.cn * (slice (D.C i) a m + ones m))
    (slice V (a + 1) m + 2 * p.q * ones m + (2 * p.q + 64 * p.cn) * slice (D.E i) a m)))))))

noncomputable def wordB (i : Nat) (l : List Pc) : Bool := rowB p D i && pcsB p D i (D.st i) l

end Check

theorem okB_spec {D : Dat} {i j : Nat} (h : okB D i j = true) : D.ok i j := by
  unfold okB at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  exact h

theorem cutB_spec {c' c : Nat} (h : cutB c' c = true) : c' ≤ c ∧ (c < 32 ∨ 32 ≤ c') := by
  unfold cutB at h
  simpa only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] using h

theorem fitsB_spec {k L : Nat} {f : Nat → Bool} (hk : 11 ≤ k) (h : fitsB k L f = true) :
    ∀ c, Fits k L c → f c = true := by
  unfold fitsB at h
  rw [Bool.and_eq_true] at h
  intro c ⟨hc, hc2⟩
  by_cases h1 : c < 32
  · rw [pl_lt h1] at hc2
    exact allBelow_spec h.1 c (by
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.add_mul, Nat.mul_comm c]; omega)
  · rw [pl_ge h1] at hc2
    have := allBelow_spec h.2 (c - 32) (by
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.add_mul, Nat.mul_comm (c - 32)]; omega)
    simpa [show c - 32 + 32 = c by omega] using this

theorem suf_of {D : Dat} {i' j' i j : Nat} (h0 : j' ≤ j)
    (h1 : j' ≠ 0 → D.c i' 0 ≤ D.c i (j - j') ∧ (D.c i (j - j') < 32 ∨ 32 ≤ D.c i' 0))
    (h2 : ∀ t < j' - 1, D.c i' (1 + t) = D.c i (j - j' + 1 + t)) : SufA (D.word i' j') (D.word i j) := by
  cases j' with
  | zero => exact Or.inl rfl
  | succ n =>
    refine Or.inr ⟨D.word i (j - (n + 1)), D.c i (j - (n + 1)), D.c i' 0,
      (List.range n).map fun t => D.c i (j - (n + 1) + 1 + t), ?_, ?_, h1 (by omega)⟩
    · apply List.ext_getElem
      · simp [Dat.word]; omega
      · intro t ht _
        simp only [Dat.word, List.length_map, List.length_range] at ht
        simp only [Dat.word, List.getElem_map, List.getElem_range]
        rcases lt_trichotomy t (j - (n + 1)) with h | h | h
        · rw [List.getElem_append_left (by simpa using h)]; simp
        · subst h; rw [List.getElem_append_right (by simp)]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_range]
          obtain ⟨u, rfl⟩ : ∃ u, t = j - (n + 1) + 1 + u := ⟨t - (j - (n + 1) + 1), by omega⟩
          simp [show j - (n + 1) + 1 + u - (j - (n + 1)) = u + 1 by omega]
    · unfold Dat.word
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro t ht
      rw [List.mem_range] at ht
      have := h2 t (by omega)
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [Nat.add_comm t 1, this]

/-- What `sufB` compares. -/
theorem sufB_fields {D : Dat} {i' j' i j : Nat} (h : sufB D i' j' i j = true) (h0 : j' ≠ 0) :
    j' ≤ j ∧ (D.c i' 0 ≤ D.c i (j - j') ∧ (D.c i (j - j') < 32 ∨ 32 ≤ D.c i' 0)) ∧ ∀ t < j' - 1, D.c i' (1 + t) = D.c i (j - j' + 1 + t) := by
  unfold sufB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beqN, Nat.ble_eq] at h
  rcases h with h | ⟨h1, h2, h3⟩
  · exact absurd h h0
  · exact ⟨h1, cutB_spec h2, fun t ht => fld_eq_of_slice h3 ht⟩

theorem sufB_spec {D : Dat} {i' j' i j : Nat} (h : sufB D i' j' i j = true) :
    SufA (D.word i' j') (D.word i j) := by
  by_cases h0 : j' = 0
  · subst h0; exact Or.inl rfl
  · obtain ⟨a, b, c⟩ := sufB_fields h h0
    exact suf_of a (fun _ => b) c

theorem rkB_spec {D : Dat} {i' j' i j : Nat} (h : rkB D i' j' i j = true) (hi : i' < D.nC) (n : Nat) :
    D.rk i' (j' + n) < D.rk i (j + n) := by
  unfold rkB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beqN, Nat.blt_eq] at h
  unfold Dat.rk
  have h1 : D.c i' 0 < 2 ^ 40 := fld_lt _ _
  have key : ∀ x y : Nat, x < y → x * D.nC + i' < y * D.nC + i := by
    intro x y hxy
    have : (x + 1) * D.nC ≤ y * D.nC := Nat.mul_le_mul_right _ hxy
    rw [Nat.add_mul] at this; omega
  change _ ∨ _ ∧ (D.c i' 0 < D.c i 0 ∨ D.c i' 0 = D.c i 0 ∧ _) at h
  rcases h with h | ⟨rfl, h | ⟨h, h'⟩⟩
  · apply key
    have : (j' + n + 1) * 2 ^ 40 ≤ (j + n) * 2 ^ 40 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at this; omega
  · apply key; omega
  · rw [h]; omega

theorem tgB_spec {p : P} {D : Dat} {i j x : Nat} {t : Tg} (h : tgB p D i j x t = true) :
    Tgt p D (D.word i j) t.g x := by
  unfold tgB at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine Or.inr ⟨t.i, t.j, okB_spec h1, ?_, h4⟩
  obtain ⟨n, hn⟩ : ∃ n, t.j = n + 1 := ⟨t.j - 1, by omega⟩
  rw [hn, word_succ]
  by_cases h5 : n = 0
  · subst h5
    simp only [hn, Nat.zero_add, Nat.beq_refl, Bool.cond_true] at h3
    exact Or.inr ⟨D.word i j, t.g, D.c t.i 0, [], rfl, rfl, cutB_spec h3⟩
  · have h6 : Nat.beq t.j 1 = false := by
      rw [Bool.eq_false_iff]; intro h; have := Nat.eq_of_beq_eq_true h; omega
    simp only [h6, Bool.cond_false, Bool.and_eq_true, beqN] at h3
    rw [hn, Nat.add_sub_cancel] at h3
    have h7 : D.c t.i n = t.g := h3.1
    rw [h7]
    exact (sufB_spec h3.2).append t.g

theorem lastB_spec {p : P} (hk : 11 ≤ p.k) {D : Dat} {i j : Nat} {r : Pc} (h : lastB p D i j r = true) (hj : D.ok i j)
    (hown : LimOk p.k (D.word i (D.len i)) (D.lim i (D.len i)))
    (hz : r.j + r.m = 0 → r.via = false ∧ LimOk p.k [] D.RL ∧ D.RL < 256)
    (hf : r.j + r.m ≠ 0 → D.ok r.i (r.j + r.m) ∧ SufA (D.word r.i (r.j + r.m)) (D.word i j) ∧
      D.rk r.i (r.j + r.m) < D.rk i j) : NF p D i j := by
  unfold lastB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beqN, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  by_cases h0 : r.j + r.m = 0
  · obtain ⟨hv, hR, hR1⟩ := hz h0
    refine NF.one (Or.inl ?_) h2 fun g hg => ?_
    · rcases h1 with h1 | h1
      · rw [h1]; exact hown
      · rw [h0, Nat.beq_refl, Bool.cond_true, Nat.mod_eq_of_lt hR1] at h1
        have : D.lim i j = D.RL := h1
        rw [this]; exact LimOk.suf hR (Or.inl rfl)
    · have h5 := fitsB_spec hk h4 g hg
      unfold gapB at h5
      simp only [hv, Bool.false_and, Bool.or_eq_true, beqN, Nat.ble_eq, Bool.false_eq_true, false_or] at h5
      rcases h5 with h5 | h5 | h5
      · by_cases h6 : j < D.len i
        · have : Nat.blt j (D.len i) = true := by simpa using h6
          rw [this, Bool.cond_true] at h5
          exact Or.inl ⟨h6, by have : g + 1 = D.c i j + 1 := h5
                               omega⟩
        · have : Nat.blt j (D.len i) = false := by
            rw [Bool.eq_false_iff]; intro h; exact h6 (by simpa using h)
          rw [this, Bool.cond_false] at h5; omega
      · exact Or.inr (Or.inl (Or.inl h5))
      · rw [List.any_eq_true] at h5
        obtain ⟨t, _, h6⟩ := h5
        rw [Bool.and_eq_true] at h6
        have h7 := Nat.eq_of_beq_eq_true h6.1
        subst h7
        exact Or.inr (Or.inl (tgB_spec h6.2))
  obtain ⟨hok, hs, hr⟩ := hf h0
  have h0' : Nat.beq (r.j + r.m) 0 = false := by
    rw [Bool.eq_false_iff]; intro h; exact h0 (Nat.eq_of_beq_eq_true h)
  rw [h0', Bool.cond_false] at h1 h3
  refine NF.one ?_ h2 fun g hg => ?_
  · rcases h1 with h1 | h1
    · left; rw [h1]; exact hown
    · exact Or.inr ⟨_, _, hok, hs, hr, h1⟩
  · have h5 := fitsB_spec hk h4 g hg
    unfold gapB at h5
    simp only [Bool.and_eq_true, Bool.or_eq_true, beqN, Nat.ble_eq] at h5
    rcases h5 with h5 | h5 | h5 | h5
    · by_cases h6 : j < D.len i
      · have : Nat.blt j (D.len i) = true := by simpa using h6
        rw [this, Bool.cond_true] at h5
        exact Or.inl ⟨h6, by have : g + 1 = D.c i j + 1 := h5
                             omega⟩
      · have : Nat.blt j (D.len i) = false := by
          rw [Bool.eq_false_iff]; intro h; exact h6 (by simpa using h)
        rw [this, Bool.cond_false] at h5; omega
    · exact Or.inr (Or.inl (Or.inl h5))
    · refine Or.inr (Or.inr ⟨r.i, r.j + r.m, hok, hs, hr, fun h6 h7 => ?_, ?_⟩)
      · have : Nat.blt (r.j + r.m) (D.len r.i) = true := by simpa using h6
        rw [this, Bool.cond_true, h7] at h5
        have h8 := h5.2
        change (!Nat.beq (D.c r.i (r.j + r.m) + 1) (D.c r.i (r.j + r.m) + 1)) = true at h8
        simp at h8
      · rcases h3 with h3 | h3
        · rw [h5.1] at h3; simp at h3
        · exact h3
    · rw [List.any_eq_true] at h5
      obtain ⟨t, _, h6⟩ := h5
      rw [Bool.and_eq_true] at h6
      have h7 := Nat.eq_of_beq_eq_true h6.1
      subst h7
      exact Or.inr (Or.inl (tgB_spec h6.2))

theorem pcB_spec {p : P} (hk : 11 ≤ p.k) {D : Dat} {i a : Nat} {r : Pc} (h : pcB p D i a r = true) (hi : i < D.nC)
    (ha : D.st i ≤ a) (hst : ∀ i < D.nC, 0 < D.st i) (hal : a + r.m ≤ D.len i)
    (hown : LimOk p.k (D.word i (D.len i)) (D.lim i (D.len i))) (hR : LimOk p.k [] D.RL) (hR1 : D.RL < 256) :
    ∀ t ≤ r.m, NF p D i (a + t) := by
  unfold pcB at h
  by_cases hz : r.j = 0
  · rw [hz, Nat.beq_refl, Bool.cond_true] at h
    simp only [Bool.and_eq_true, beqN, Bool.not_eq_true'] at h
    obtain ⟨h1, h2, h3⟩ := h
    intro t ht
    have : t = 0 := by omega
    subst this
    exact lastB_spec hk h3 ⟨hi, ha, by omega⟩ hown (fun _ => ⟨h2, hR, hR1⟩) (fun h => absurd (by omega) h)
  have hz' : Nat.beq r.j 0 = false := by
    rw [Bool.eq_false_iff]; intro h; exact hz (Nat.eq_of_beq_eq_true h)
  rw [hz', Bool.cond_false] at h
  simp only [Bool.and_eq_true, Nat.ble_eq, beqN] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have ok1 := okB_spec h1
  have hpos := hst _ ok1.1
  have ok' : ∀ t ≤ r.m, D.ok r.i (r.j + t) := fun t ht => ⟨ok1.1, by have := ok1.2.1; omega, by omega⟩
  obtain ⟨e1, e2, e3⟩ := sufB_fields h4 (by have := ok1.2.1; omega)
  have hj0 : 0 < r.j := by have := ok1.2.1; omega
  intro t ht
  have hsuf : SufA (D.word r.i (r.j + t)) (D.word i (a + t)) := by
    refine suf_of (by omega) (fun _ => ?_) fun u hu => ?_
    · rw [show a + t - (r.j + t) = a + r.m - (r.j + r.m) by omega]; exact e2
    · rw [show a + t - (r.j + t) = a + r.m - (r.j + r.m) by omega]; exact e3 u (by omega)
  have hrk := rkB_spec h3 ok1.1 t
  by_cases hl : t = r.m
  · subst hl
    exact lastB_spec hk h6 ⟨hi, by omega, hal⟩ hown (fun h => absurd h (by omega)) (fun _ => ⟨ok' _ ht, hsuf, hrk⟩)
  · refine NF.rep r.i (r.j + t) (ok' t ht) hsuf hrk (by omega) (by omega) ?_ (fld_eq_of_slice h5 (by omega))
    have := e3 (r.j + t - 1) (by omega)
    rw [show 1 + (r.j + t - 1) = r.j + t by omega, show a + r.m - (r.j + r.m) + 1 + (r.j + t - 1) = a + t by omega] at this
    exact this

theorem pcsB_spec {p : P} (hk : 11 ≤ p.k) {D : Dat} {i : Nat} (hi : i < D.nC) (hst : ∀ i < D.nC, 0 < D.st i)
    (hown : LimOk p.k (D.word i (D.len i)) (D.lim i (D.len i))) (hR : LimOk p.k [] D.RL) (hR1 : D.RL < 256) :
    ∀ (l : List Pc) (a : Nat), D.st i ≤ a → pcsB p D i a l = true → ∀ j, a ≤ j → j ≤ D.len i → NF p D i j
  | [], a, _, h, j, h1, h2 => by
    have h : Nat.beq a (D.len i + 1) = true := h
    have := Nat.eq_of_beq_eq_true h; omega
  | r :: l, a, ha, h, j, h1, h2 => by
    have h : (Nat.ble (a + r.m) (D.len i) && (pcB p D i a r && force (a + r.m + 1) (fun a => pcsB p D i a l))) = true := h
    rw [force_eq] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    by_cases hj : j ≤ a + r.m
    · have := pcB_spec hk h.2.1 hi ha hst h.1 hown hR hR1 (j - a) (by omega)
      rwa [show a + (j - a) = j by omega] at this
    · exact pcsB_spec hk hi hst hown hR hR1 l _ (by omega) h.2.2 j (by omega) h2

theorem rowB_spec {p : P} {D : Dat} {i : Nat} (hcn : 2 * p.cn * 64 ≤ 2 ^ 38) (hq : 2 * p.q ≤ 2 ^ 37)
    (h : rowB p D i = true) : 0 < D.st i ∧ D.st i ≤ D.len i ∧
      (∀ j, D.st i ≤ j → j < D.len i → D.v i j + 2 * p.cn * gn (D.c i j) ≤ D.v i (j + 1) + ls p.q (D.c i j)) ∧
      ∀ j, D.st i ≤ j → j ≤ D.len i → D.v i j ≤ D.s i j := by
  unfold rowB at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h7, h8, h6⟩ := h
  rw [slice_eq_pack] at h3 h4 h7
  have s7 := small_spec (by norm_num) (fun j _ => fld_lt _ _) h7
  rw [slice_eq_pack, slice_eq_pack, mul_pack] at h8
  have s8 := leAll_spec (fun t ht => by have := s7 t ht; omega) (fun t ht => fld_lt _ _) h8
  have s3 := small_spec (by norm_num) (fun j _ => fld_lt _ _) h3
  have s4 := small_spec (by norm_num) (fun j _ => fld_lt _ _) h4
  refine ⟨h1, h2, fun j hj1 hj2 => ?_, fun j hj1 hj2 => ?_⟩
  · rw [slice_eq_pack, slice_eq_pack, slice_eq_pack, slice_eq_pack, ones_eq, pack_add, mul_pack, mul_pack, mul_pack,
      pack_add, pack_add, pack_add] at h6
    have := leAll_spec (fun t ht => ?_) (fun t ht => ?_) h6 (j - D.st i) (by omega)
    · have a7 := s7 (j - D.st i) (by omega)
      have a8 := s8 (j - D.st i) (by omega)
      rw [show D.st i + (j - D.st i) = j by omega] at a7 a8
      rw [show D.st i + (j - D.st i) = j by omega, show D.st i + 1 + (j - D.st i) = j + 1 by omega] at this
      unfold Dat.v Dat.c
      generalize fld (D.E i) j = e at this a7 a8
      generalize fld (D.C i) j = c at this a8 ⊢
      have a9 : e = 0 ∨ e = 1 := by omega
      by_cases hc : c < 32
      · rw [gn_lt hc, ls_lt hc]
        rcases a9 with rfl | rfl <;> omega
      · rw [gn_ge hc, ls_ge hc]
        have b1 : 2 * p.cn * (c + 1) = 2 * p.cn * (c - 31) + 64 * p.cn := by
          obtain ⟨u, rfl⟩ : ∃ u, c = u + 31 := ⟨c - 31, by omega⟩
          rw [Nat.add_sub_cancel]; ring
        rcases a9 with rfl | rfl <;> omega
    · have a1 := s3 t (by omega)
      have a2 := s4 t ht
      have a3 : 2 * p.cn * (fld (D.C i) (D.st i + t) + 1) ≤ 2 * p.cn * 64 := Nat.mul_le_mul_left _ (by omega)
      omega
    · have a1 := s3 (t + 1) (by omega)
      have a7 := s7 t ht
      rw [show D.st i + (t + 1) = D.st i + 1 + t by omega] at a1
      have a3 : (2 * p.q + 64 * p.cn) * fld (D.E i) (D.st i + t) ≤ (2 * p.q + 64 * p.cn) * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
  · rw [slice_eq_pack, slice_eq_pack, mul_pack] at h5
    have := leAll_spec (fun t ht => ?_) (fun t ht => fld_lt _ _) h5 (j - D.st i) (by omega)
    · rw [show D.st i + (j - D.st i) = j by omega] at this
      unfold Dat.v Dat.s; omega
    · have a1 := s3 t ht
      omega

/-- All the facts, from the checks of the single words. -/
theorem facts_of {p : P} {D : Dat} (hk : 11 ≤ p.k) (hcn : 2 * p.cn * 64 ≤ 2 ^ 38) (hq : 2 * p.q ≤ 2 ^ 37)
    (hw : ∀ i < D.nC, ∃ l, wordB p D i l = true)
    (hown : ∀ i < D.nC, LimOk p.k (D.word i (D.len i)) (D.lim i (D.len i)))
    (rlim : LimOk p.k [] D.RL) (hR1 : D.RL < 256)
    (rcap : 2 * p.cn + 2 * p.cn * (D.RL / (p.k - 3)) ≤ p.bn)
    (redge : ∀ g, Fits p.k D.RL g → Tgt p D [] g (2 * p.cn)) : Facts p D := by
  have hrow : ∀ i < D.nC, 0 < D.st i ∧ D.st i ≤ D.len i ∧
      (∀ j, D.st i ≤ j → j < D.len i → D.v i j + 2 * p.cn * gn (D.c i j) ≤ D.v i (j + 1) + ls p.q (D.c i j)) ∧
      ∀ j, D.st i ≤ j → j ≤ D.len i → D.v i j ≤ D.s i j := fun i hi => by
    obtain ⟨l, hl⟩ := hw i hi
    unfold wordB at hl; rw [Bool.and_eq_true] at hl
    exact rowB_spec hcn hq hl.1
  refine ⟨hk, fun i j h => ?_, fun i j h hj => (hrow i h.1).2.2.1 j h.2.1 hj, fun i j h => (hrow i h.1).2.2.2 j h.2.1 h.2.2,
    rlim, hR1, rcap, redge⟩
  obtain ⟨l, hl⟩ := hw i h.1
  unfold wordB at hl; rw [Bool.and_eq_true] at hl
  exact pcsB_spec hk h.1 (fun i hi => (hrow i hi).1) (hown i h.1) rlim hR1 l _ (le_refl _) hl.2 j h.2.1 h.2.2

/-- `wordB` for the words from `i` on. -/
noncomputable def wordsB (p : P) (D : Dat) (i : Nat) (ls : List (List Pc)) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun l _ ih i => wordB p D i l && force (i + 1) ih) ls i

theorem wordsB_spec' {p : P} {D : Dat} : ∀ (ls : List (List Pc)) (a : Nat), wordsB p D a ls = true →
    ∀ i, a ≤ i → i < a + ls.length → ∃ l, wordB p D i l = true
  | [], a, _, i, h1, h2 => by simp at h2; omega
  | l :: ls, a, h, i, h1, h2 => by
    have h : (wordB p D a l && force (a + 1) (fun a => wordsB p D a ls)) = true := h
    rw [force_eq] at h
    rw [Bool.and_eq_true] at h
    by_cases h3 : i = a
    · subst h3; exact ⟨l, h.1⟩
    · exact wordsB_spec' ls (a + 1) h.2 i (by omega) (by simp only [List.length_cons] at h2; omega)

theorem wordsB_spec {p : P} {D : Dat} {ls : List (List Pc)} {a b : Nat}
    (h : (Nat.beq b (a + ls.length) && wordsB p D a ls) = true) :
    ∀ i, a ≤ i → i < b → ∃ l, wordB p D i l = true := by
  rw [Bool.and_eq_true, beqN] at h
  intro i h1 h2
  exact wordsB_spec' ls a h.2 i h1 (by omega)

/-- The gaps at the start of a chain. -/
theorem rootB_spec {p : P} (hk : 11 ≤ p.k) {D : Dat} {n x : Nat} {l : List Tg}
    (h : fitsB p.k n (fun g => Nat.ble (x + 2 * p.cn * gn g) (2 * p.cn + ls p.q g) ||
      l.any fun t => Nat.beq t.g g && tgB p D 0 0 x t) = true) : ∀ g, Fits p.k n g → Tgt p D [] g x := by
  intro g hg
  have h5 := fitsB_spec hk h g hg
  simp only [Bool.or_eq_true, Nat.ble_eq] at h5
  rcases h5 with h5 | h5
  · exact Or.inl h5
  · rw [List.any_eq_true] at h5
    obtain ⟨t, _, h6⟩ := h5
    rw [Bool.and_eq_true] at h6
    have h7 := Nat.eq_of_beq_eq_true h6.1
    subst h7
    exact tgB_spec h6.2

end SuperpermLowerBounds.Tropic.GapA
