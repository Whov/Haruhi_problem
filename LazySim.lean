import LazySound
import GapSim

/-!
# From a successful search to the lower bound

The chain is read letter by letter, as in `GapSim.lean`. After a section that lost at most three pieces the state is
a word of letters `gs` that the search has covered (`St`) and the number `z` of perfect sections since then; the
irregular section, pieces of deficit 2 and 1 and then `k - 4` full ones, is followed in the same way. After any other
letter only the letter itself and the window flag are remembered.
-/

namespace SuperpermLowerBounds.Tropic.Lazy

open Hunter PreimageChain SuperpermutationBounds S ChainC
open GapEval (P Pot isStd nxF sym w start stepOk endOk startOk bad' badS le? ix stream allBelow)
open LazyEval
open SuperpermLowerBounds.Tropic.Gap (allBelow_spec bad'_infix bad'_suffix badS_infix nextF_eq
  stream_full stream_door sym_eq isStd_iff exp_append exp_single nxF_lt w_mono end_le nextF_some)

/-- The search covers the word of letters `gs` with score `v`. -/
def St (p : P) (C : List Ctx) (ts : List (Nat × Nat)) (gs : List Nat) (v : Int) : Prop :=
  ∃ Gu a : Int, Good p C ts Gu gs a ∧ v = (p.bn : Int) - 2 * Gu + 2 * a

/-- What the search shows about the contexts. -/
structure CtxFacts (p : P) (C : List Ctx) (ts : List (Nat × Nat)) : Prop where
  good : ∀ c ∈ C, Good p C ts c.G c.w.reverse 0
  root : ∃ v : Int, St p C ts [] v ∧ 2 * (p.cn : Int) ≤ v

theorem ctxFacts {p : P} {C : List Ctx} {ts : List (Nat × Nat)} (hg : ∀ c ∈ C, Good p C ts c.G c.w.reverse 0)
    (h0 : rootOk p C = true) : CtxFacts p C ts := by
  refine ⟨hg, ?_⟩
  unfold rootOk at h0
  obtain ⟨c, hc, h1⟩ := List.any_eq_true.mp h0
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h1
  have h2 := hg c hc
  rw [h1.1] at h2
  exact ⟨_, ⟨c.G, 0, h2, rfl⟩, by linarith [h1.2]⟩

/-- The next letter of the long memory. -/
theorem St.next {p : P} {C : List Ctx} {ts : List (Nat × Nat)} (hF : CtxFacts p C ts) {gs : List Nat} {v : Int}
    (h : St p C ts gs v) {z e : Nat} (he : e < 4) (hinf : rawL p.k (gs ++ [4 * z + e]) <:+: ts) :
    ∃ gs' v', St p C ts gs' v' ∧ Suf gs' (gs ++ [4 * z + e]) ∧ v + 2 * gain p z e ≤ v' := by
  obtain ⟨Gu, a, hg, rfl⟩ := h
  obtain ⟨_, h2⟩ := hg
  by_cases hc : Cov C Gu (gs ++ [4 * z + e]) (a + gain p z e)
  · obtain ⟨c, hc, h6, h7⟩ := hc
    exact ⟨_, _, ⟨c.G, 0, hF.good c hc, rfl⟩, h7, by linarith⟩
  · exact ⟨_, _, ⟨Gu, _, h2 z e he hinf hc, rfl⟩, Suf.refl _, by linarith⟩

theorem St.cap {p : P} {C : List Ctx} {ts : List (Nat × Nat)} {gs : List Nat} {v : Int}
    (h : St p C ts gs v) {n : Nat} (hinf : rawL p.k gs ++ stream p.k n <:+: ts) :
    v + 2 * ((p.cn : Int) * ((n / (p.k - 3) : Nat) : Int)) ≤ (p.bn : Int) := by
  obtain ⟨Gu, a, hg, rfl⟩ := h
  obtain ⟨h1, _⟩ := hg
  have := h1 n hinf
  linarith

theorem gain_short (p : P) {z e : Nat} (he : e < 3) :
    2 * gain p z e = 2 * (p.cn : Int) * ((z : Int) + 1) - 2 * (p.q : Int) * ((e : Int) + 1) := by
  unfold gain
  have : (e == 3) = false := by simp; omega
  rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]; ring

/-- What the check on pairs of letters says. -/
structure PairFacts (p : P) (T : Pot) : Prop where
  start_step : ∀ d < p.k - 1, ∀ t < 5, ¬ (d = 0 ∧ t = 4) → stepOk p T (start p) 1 0 d t = true
  start_end : ∀ d < p.k - 1, endOk p (start p) 1 0 d = true
  letter : ∀ m < p.k - 2, ∀ d < p.k - 1, ∀ t < 5, ¬ (d = 0 ∧ t = 4) → LazyEval.letterOk p T m d t = true
  irr : irrOk p T = true
  irr2 : irr2Ok p T = true
  w_perfect : w p (p.k - 4) 2 = 2 * (p.cn : Int)
  w_irr : w p 0 1 + 2 * (p.cn : Int) ≤ 2 * xw p
  back : (p.bn : Int) + w p (p.k - 8) 2 ≤ 2 * (p.cn : Int)
  neg : w p (p.k - 5) 2 ≤ 0

theorem pairFacts {p : P} {T : Pot} (hk : 8 ≤ p.k) (hc : p.cn ≤ p.q * (p.k - 5)) (h : LazyEval.pairsOk p T = true) :
    PairFacts p T := by
  unfold LazyEval.pairsOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h5⟩, h6⟩, h3⟩, h4⟩ := h
  unfold startOk at h1
  have hle : p.cn ≤ p.q * (p.k - 3) := hc.trans (Nat.mul_le_mul_left _ (by omega))
  refine ⟨fun d hd t ht hdt => ?_, fun d hd => ?_, fun m hm d hd t ht hdt => ?_, h5, h6, ?_, ?_, h3, h4⟩
  · have h5 := allBelow_spec h1 d hd
    rw [Bool.and_eq_true] at h5
    have h6 := allBelow_spec h5.1 t ht
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h6
    tauto
  · have h5 := allBelow_spec h1 d hd
    rw [Bool.and_eq_true] at h5
    exact h5.2
  · have h5 := allBelow_spec (allBelow_spec (allBelow_spec h2 m hm) d hd) t ht
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h5
    tauto
  · have h5 : ((p.k - 4 : Nat) : Int) = ((p.k - 3 : Nat) : Int) - 1 := by omega
    unfold w GapEval.P.A
    rw [Nat.cast_sub hle, h5]; push_cast; ring
  · have h5 : ((p.k - 3 : Nat) : Int) = (p.k : Int) - 3 := by omega
    unfold w GapEval.P.A xw
    rw [Nat.cast_sub hle, Nat.cast_mul, h5]
    generalize (p.q : Int) * ((p.k : Int) - 3) = X
    push_cast
    omega

theorem afterG_spec {p : P} {T : Pot} {a : Nat × Nat × Nat} {x : Int} {f : Nat} {ex : Nat → Nat → Nat → Bool}
    {exE : Nat → Nat → Bool} (h : afterG p T a x f ex exE = true) {m d : Nat} (hm : m < p.k - 2) (hd : d < p.k - 1) :
    bad' p.k a m d = true ∨
      ((∀ t < 5, (d = 0 ∧ t = 4) ∨ ex m d t = true ∨ stepOk p T x f m d t = true ∨ badS p.k a m d t = true) ∧
      (exE m d = true ∨ endOk p x f m d = true)) := by
  unfold afterG at h
  have h1 := allBelow_spec (allBelow_spec h m hm) d hd
  rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
  · refine Or.inr ?_
    rw [Bool.and_eq_true] at h2
    refine ⟨fun t ht => ?_, by simpa using h2.2⟩
    have h3 := allBelow_spec h2.1 t ht
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h3
    tauto
  · exact Or.inl h2

theorem isIrr_iff {m d t : Nat} : isIrr m d t = true ↔ m = 0 ∧ d = 1 ∧ t = 4 := by
  unfold isIrr; simp [and_assoc]

/-- What is known after the letters `done`, with window flag `f` and score `sc`. -/
inductive Inv (p : P) (T : Pot) (C : List Ctx) (ts : List (Nat × Nat)) : List (Nat × Nat × Nat) → Nat → Int → Prop where
  | start : Inv p T C ts [] 1 (start p)
  | std {pre : List (Nat × Nat × Nat)} {m : Nat} {sc v : Int} {z : Nat} {gs : List Nat} :
      m ≤ p.k - 4 → St p C ts gs v →
      rawL p.k gs ++ stream p.k ((p.k - 3) * z + 1) <:+ expandMacroList (pre ++ [(m, 2, 4)]) →
      sc ≤ v + 2 * (p.cn : Int) * (z : Int) →
      Inv p T C ts (pre ++ [(m, 2, 4)]) 2 sc
  | irr {pre : List (Nat × Nat × Nat)} {sc v : Int} {z : Nat} {gs : List Nat} :
      St p C ts gs v →
      rawL p.k gs ++ (stream p.k ((p.k - 3) * z + 1) ++ [(1, 4)]) <:+ expandMacroList (pre ++ [(0, 1, 4)]) →
      sc ≤ v + 2 * (p.cn : Int) * (z : Int) + w p 0 1 → sc ≤ (p.bn : Int) + w p 0 1 →
      Inv p T C ts (pre ++ [(0, 1, 4)]) 2 sc
  | irr2 {pre : List (Nat × Nat × Nat)} {t : Nat} {sc x : Int} :
      t < 4 → T.at (ix p.k (p.k - 4) 2 t 2) = some x → sc ≤ x + w p 0 1 →
      Inv p T C ts (pre ++ [(p.k - 4, 2, t)] ++ [(0, 1, 4)]) 2 sc
  | other {pre : List (Nat × Nat × Nat)} {m d t f : Nat} {sc x : Int} :
      m < p.k - 2 → d < p.k - 1 → t < 5 → ¬ (d = 0 ∧ t = 4) → isStd p.k m d t = false → f < 3 →
      T.at (ix p.k m d t f) = some x → sc ≤ x →
      Inv p T C ts (pre ++ [(m, d, t)]) f sc

/-- After a covered step the invariant holds. -/
theorem land {p : P} {T : Pot} {C : List Ctx} {ts : List (Nat × Nat)} (hF : CtxFacts p C ts) (hk : 8 ≤ p.k)
    {done : List (Nat × Nat × Nat)} {f m d t : Nat} {x sc : Int}
    (hs : stepOk p T x f m d t = true) (hsc : sc ≤ x) (hm : m < p.k - 2) (hd : d < p.k - 1) (ht : t < 5)
    (hdt : ¬ (d = 0 ∧ t = 4)) (hf : nxF f m d ≠ 3) :
    Inv p T C ts (done ++ [(m, d, t)]) (nxF f m d) (sc + w p m d) := by
  unfold stepOk at hs
  have hg : (nxF f m d == 3) = false := by simpa using hf
  simp only [hg, Bool.false_or] at hs
  by_cases hst : isStd p.k m d t = true
  · simp only [hst, ↓reduceIte, decide_eq_true_eq] at hs
    obtain ⟨rfl, rfl, hm4⟩ := isStd_iff.mp hst
    have h2 : nxF f m 2 = 2 := by
      unfold nxF at hf ⊢
      split at hf
      · exact absurd rfl hf
      · rename_i h1; rw [ite_eq_right h1]; rfl
    rw [h2]
    obtain ⟨v0, hv0, hv0'⟩ := hF.root
    refine Inv.std (z := 0) (gs := []) hm4 hv0 ?_ ?_
    · rw [exp_append, exp_single]
      refine ⟨expandMacroList done ++ List.replicate m (0, 4), ?_⟩
      simp [rawL, stream, expandSym]
    · push_cast; linarith
  · have hst' : isStd p.k m d t = false := by simpa using hst
    simp only [hst', Bool.false_eq_true, ↓reduceIte] at hs
    cases hT : T.at (ix p.k m d t (nxF f m d)) with
    | none => rw [hT] at hs; simp [le?] at hs
    | some y =>
      rw [hT] at hs
      simp only [le?, decide_eq_true_eq] at hs
      exact Inv.other hm hd ht hdt hst' (nxF_lt hf) hT (by linarith)

section Sim

variable {p : P} {T : Pot} {C : List Ctx} {ts : List (Nat × Nat)} (hF : CtxFacts p C ts) (hP : PairFacts p T)
  (hk : 8 ≤ p.k) (hk15 : p.k ≤ 15) {L : List (List (List Nat))} (hchain : S.IsWChain p.k L)
  (hmatch : MatchesWord p.k ts L)

/-- After a section the score is at most `bn`. -/
theorem std_cap (hk : 8 ≤ p.k) {z : Nat} {gs : List Nat} {sc v : Int} (hu : St p C ts gs v)
    (hinf : rawL p.k gs ++ stream p.k ((p.k - 3) * z + 1) <:+: ts)
    (hsc : sc ≤ v + 2 * (p.cn : Int) * (z : Int)) : sc ≤ (p.bn : Int) := by
  have h1 := hu.cap hinf
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero] at h1
  linarith

include hF hP hk hk15 hchain hmatch

theorem irr2_facts {t : Nat} {x : Int} (ht : t < 4) (hT : T.at (ix p.k (p.k - 4) 2 t 2) = some x) :
    afterG p T (0, 1, 4) (x + w p 0 1) 2 (fun m _ _ => Nat.ble 2 m) (fun m _ => Nat.ble 2 m) = true ∧
      ∀ l, expandSym (p.k - 4) 2 t ++ expandSym 0 1 4 ++ (List.replicate 2 (0, 4) ++ l) <:+: ts → False := by
  have h1 := hP.irr2
  unfold irr2Ok at h1
  have h2 := allBelow_spec (allBelow_spec h1 t ht) 2 (by omega)
  simp only [hT, Bool.and_eq_true] at h2
  refine ⟨h2.2, fun l hl => ?_⟩
  refine not_infix_of_wordCollides (by omega) hk15 hchain hmatch ((Native.wordCollides_eq _ _).trans h2.1.2) ?_
  refine List.IsInfix.trans ?_ hl
  refine List.IsPrefix.isInfix ⟨l, ?_⟩
  simp [sym_eq]

theorem step {done : List (Nat × Nat × Nat)} {f m d t : Nat} {sc : Int} {tl : List (Nat × Nat)}
    (hinv : Inv p T C ts done f sc) (hts : ts = expandMacroList done ++ expandSym m d t ++ tl)
    (hm : m < p.k - 2) (hd : d < p.k - 1) (ht : t < 5) (hdt : ¬ (d = 0 ∧ t = 4)) (hf : nxF f m d ≠ 3) :
    Inv p T C ts (done ++ [(m, d, t)]) (nxF f m d) (sc + w p m d) := by
  cases hinv with
  | start =>
    have hm0 : m = 0 := by
      by_contra h
      apply hf
      unfold nxF
      have : Nat.ble 1 m = true := Nat.ble_eq.mpr (by omega)
      simp [this]
    subst hm0
    exact land hF hk (hP.start_step d hd t ht hdt) (le_refl _) hm hd ht hdt hf
  | @other pre m0 d0 t0 _ _ x hm0 hd0 ht0 hdt0 hst0 hf3 hT hsc =>
    have h1 := hP.letter m0 hm0 d0 hd0 t0 ht0 hdt0
    unfold LazyEval.letterOk at h1
    simp only [hst0, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := allBelow_spec h1 f hf3
    simp only [hT] at h2
    have hts0 := hts
    rw [exp_append, exp_single] at hts
    rcases afterG_spec h2 hm hd with h3 | ⟨h3, _⟩
    · refine False.elim (bad'_infix (by omega) hk15 hchain hmatch h3 (t := t) ?_)
      exact ⟨expandMacroList pre, tl, by rw [hts]; simp [expandSym]⟩
    · rcases h3 t ht with h4 | h4 | h4 | h4
      · exact absurd h4 hdt
      · simp only [Bool.and_eq_true, beq_iff_eq] at h4
        obtain ⟨⟨rfl, rfl⟩, h4⟩ := h4
        obtain ⟨rfl, rfl, rfl⟩ := isIrr_iff.mp h4
        have ht4 : t0 < 4 := by
          rcases Nat.lt_or_ge t0 4 with h5 | h5
          · exact h5
          · obtain rfl : t0 = 4 := by omega
            rw [isStd_iff.mpr ⟨rfl, rfl, le_refl _⟩] at hst0
            cases hst0
        have h5 := hP.irr2
        unfold irr2Ok at h5
        have h6 := allBelow_spec (allBelow_spec h5 t0 ht4) f hf3
        simp only [hT, Bool.and_eq_true, beq_iff_eq] at h6
        obtain rfl : f = 2 := h6.1.1
        have h7 : nxF 2 0 1 = 2 := by decide
        rw [h7]
        exact Inv.irr2 ht4 hT (by linarith)
      · exact land hF hk h4 hsc hm hd ht hdt hf
      · refine False.elim (badS_infix (by omega) hk15 hchain hmatch h4 ?_)
        exact ⟨expandMacroList pre, tl, by rw [hts]; simp⟩
  | @irr2 pre t0 _ x ht0 hT hsc =>
    obtain ⟨h1, h2⟩ := irr2_facts hF hP hk hk15 hchain hmatch ht0 hT
    rw [exp_append, exp_append, exp_single, exp_single] at hts
    rcases afterG_spec h1 hm hd with h3 | ⟨h3, _⟩
    · refine False.elim (bad'_infix (by omega) hk15 hchain hmatch h3 (t := t) ?_)
      exact ⟨expandMacroList pre ++ expandSym (p.k - 4) 2 t0, tl, by rw [hts]; simp [expandSym]⟩
    · rcases h3 t ht with h4 | h4 | h4 | h4
      · exact absurd h4 hdt
      · refine (h2 (List.replicate (m - 2) (0, 4) ++ [(d, t)]) ?_).elim
        refine ⟨expandMacroList pre, tl, ?_⟩
        have h5 : List.replicate m ((0 : Nat), (4 : Nat)) = List.replicate 2 (0, 4) ++ List.replicate (m - 2) (0, 4) := by
          rw [← List.replicate_add]; congr 1; have := Nat.le_of_ble_eq_true h4; omega
        rw [hts, expandSym, expandSym, expandSym, h5]; simp only [List.append_assoc]
      · exact land hF hk h4 hsc hm hd ht hdt hf
      · refine False.elim (badS_infix (by omega) hk15 hchain hmatch h4 ?_)
        exact ⟨expandMacroList pre ++ expandSym (p.k - 4) 2 t0, tl, by rw [hts]; simp⟩
  | @irr pre _ v z gs hu hsuf hsc hsc2 =>
    rcases afterG_spec hP.irr hm hd with h3 | ⟨h3, _⟩
    · refine False.elim (bad'_infix (by omega) hk15 hchain hmatch h3 (t := t) ?_)
      rw [exp_append, exp_single] at hts
      exact ⟨expandMacroList pre, tl, by rw [hts]; simp [expandSym]⟩
    · rcases h3 t ht with h4 | h4 | h4 | h4
      · exact absurd h4 hdt
      · simp only [Bool.and_eq_true, beq_iff_eq] at h4
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
        have hraw : rawL p.k (gs ++ [4 * z + 3]) =
            rawL p.k gs ++ (stream p.k ((p.k - 3) * z + 1) ++ [(1, 4)]) ++ List.replicate (p.k - 4) (0, 4) := by
          rw [rawL_append, rawL_single, lpieces_irr]; simp
        obtain ⟨y, hy⟩ := hsuf
        obtain ⟨gs', v', hu', hgs', hv'⟩ := hu.next hF (z := z) (e := 3) (by omega)
          ⟨y, [(2, 4)] ++ tl, by rw [hts, ← hy, hraw, expandSym]; simp [List.append_assoc]⟩
        have h2 : nxF 2 (p.k - 4) 2 = 2 := by unfold nxF; simp
        rw [h2]
        refine Inv.std (z := 0) (gs := gs') (le_refl _) hu' ?_ ?_
        · obtain ⟨y', hy'⟩ := hgs'.raw (k := p.k)
          refine ⟨y ++ y', ?_⟩
          rw [exp_append (pre ++ [(0, 1, 4)]), ← hy, exp_single, expandSym]
          calc y ++ y' ++ (rawL p.k gs' ++ stream p.k ((p.k - 3) * 0 + 1))
              = y ++ (y' ++ rawL p.k gs') ++ [(2, 4)] := by simp [stream, List.append_assoc]
            _ = _ := by rw [hy', hraw]; simp [List.append_assoc]
        · have h5 := hP.w_perfect
          have h6 := hP.w_irr
          have h7 : gain p z 3 = (p.cn : Int) * (z : Int) + xw p := by unfold gain; simp
          rw [h7] at hv'
          push_cast
          rw [h5]; linarith
      · exact land hF hk h4 hsc2 hm hd ht hdt hf
      · refine False.elim (badS_infix (by omega) hk15 hchain hmatch h4 ?_)
        rw [exp_append, exp_single] at hts
        exact ⟨expandMacroList pre, tl, by rw [hts]; simp⟩
  | @std pre m0 _ v z gs hm0 hu hsuf hsc =>
    have hinf0 : ∀ l : List (Nat × Nat), l <+: expandSym m d t →
        rawL p.k gs ++ stream p.k ((p.k - 3) * z + 1) ++ l <:+: ts := by
      rintro l ⟨l', hl'⟩
      obtain ⟨y, hy⟩ := hsuf
      refine ⟨y, l' ++ tl, ?_⟩
      rw [hts, ← hy, ← hl']; simp [List.append_assoc]
    have hcap := std_cap hk hu (by simpa using hinf0 [] List.nil_prefix) hsc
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
      · by_cases h5 : p.k - 7 ≤ m
        · -- a section that lost at most three pieces
          obtain ⟨e, he, hme⟩ : ∃ e < 3, m + 1 = p.k - 4 - e := ⟨p.k - 5 - m, by omega, by omega⟩
          have hsw : stream p.k ((p.k - 3) * z + 1) ++ List.replicate m (0, 4) = lpieces p.k (4 * z + e) := by
            rw [stream_full p.k z m (by omega) (by omega), lpieces_small _ _ _ he]
            congr 1; omega
          have hraw : rawL p.k (gs ++ [4 * z + e]) =
              rawL p.k gs ++ (stream p.k ((p.k - 3) * z + 1) ++ List.replicate m (0, 4)) := by
            rw [rawL_append, rawL_single, hsw]
          have hinf : rawL p.k (gs ++ [4 * z + e]) <:+: ts := by
            rw [hraw, ← List.append_assoc]
            exact hinf0 _ ⟨[(2, 4)], rfl⟩
          obtain ⟨gs', v', hu', hgs', hv'⟩ := hu.next hF (by omega) hinf
          refine Inv.std (z := 0) (gs := gs') hm4 hu' ?_ ?_
          · obtain ⟨y, hy⟩ := hsuf
            obtain ⟨y', hy'⟩ := hgs'.raw (k := p.k)
            refine ⟨y ++ y', ?_⟩
            rw [exp_append (pre ++ [(m0, 2, 4)]), ← hy, exp_single, expandSym]
            calc y ++ y' ++ (rawL p.k gs' ++ stream p.k ((p.k - 3) * 0 + 1))
                = y ++ (y' ++ rawL p.k gs') ++ [(2, 4)] := by simp [stream, List.append_assoc]
              _ = _ := by rw [hy', hraw]; simp [List.append_assoc]
          · have h6 : w p m 2 = 2 * (p.cn : Int) - 2 * (p.q : Int) * ((e : Int) + 1) := by
              have h7 := hP.w_perfect
              have h8 : ((m : Nat) : Int) = ((p.k - 4 : Nat) : Int) - ((e : Int) + 1) := by omega
              unfold w at h7 ⊢
              rw [h8]; linarith
            rw [gain_short p he] at hv'
            push_cast
            rw [h6]; linarith
        · -- four or more pieces lost
          obtain ⟨v0, hv0, hv0'⟩ := hF.root
          refine Inv.std (z := 0) (gs := []) hm4 hv0 ?_ ?_
          · rw [exp_append (pre ++ [(m0, 2, 4)]), exp_single]
            refine ⟨expandMacroList (pre ++ [(m0, 2, 4)]) ++ List.replicate m (0, 4), ?_⟩
            simp [rawL, stream, expandSym]
          · have h6 := w_mono p (show m ≤ p.k - 8 by omega) 2
            have h7 := hP.back
            push_cast; linarith
    · have h1 := hP.letter m0 (by omega) 2 (by omega) 4 (by omega) (by omega)
      unfold LazyEval.letterOk at h1
      simp only [isStd_iff.mpr ⟨rfl, rfl, hm0⟩, ↓reduceIte] at h1
      rcases afterG_spec h1 hm hd with h3 | ⟨h3, _⟩
      · rw [exp_append, exp_single] at hts
        refine False.elim (bad'_infix (by omega) hk15 hchain hmatch h3 (t := t) ?_)
        exact ⟨expandMacroList pre, tl, by rw [hts]; simp [expandSym]⟩
      · rcases h3 t ht with h4 | h4 | h4 | h4
        · exact absurd h4 hdt
        · rcases Bool.or_eq_true_iff.mp h4 with h4 | h4
          · exact absurd h4 hst
          · obtain ⟨rfl, rfl, rfl⟩ := isIrr_iff.mp h4
            have h7 : nxF 2 0 1 = 2 := by decide
            rw [h7]
            refine Inv.irr (z := z) (gs := gs) hu ?_ (by linarith) (by linarith)
            obtain ⟨y, hy⟩ := hsuf
            refine ⟨y, ?_⟩
            rw [exp_append (pre ++ [(m0, 2, 4)]), ← hy, exp_single]
            simp [expandSym, List.append_assoc]
        · exact land hF hk h4 hcap hm hd ht hdt hf
        · rw [exp_append, exp_single] at hts
          refine False.elim (badS_infix (by omega) hk15 hchain hmatch h4 ?_)
          exact ⟨expandMacroList pre, tl, by rw [hts]; simp⟩

theorem finish {done : List (Nat × Nat × Nat)} {f m d : Nat} {sc : Int}
    (hinv : Inv p T C ts done f sc) (hts : ts = expandMacroList done ++ List.replicate m (0, 4))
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
    have h1 := hP.letter m0 hm0 d0 hd0 t0 ht0 hdt0
    unfold LazyEval.letterOk at h1
    simp only [hst0, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := allBelow_spec h1 f hf3
    simp only [hT] at h2
    rw [exp_append, exp_single] at hts
    rcases afterG_spec h2 hm hd with h3 | ⟨_, h3⟩
    · refine False.elim (bad'_suffix (by omega) hk15 hchain hmatch h3 hlast ?_)
      exact ⟨expandMacroList pre, by rw [hts]; simp⟩
    · rcases h3 with h3 | h3
      · simp at h3
      · exact end_le h3 hf hsc
  | @irr2 pre t0 _ x ht0 hT hsc =>
    obtain ⟨h1, h2⟩ := irr2_facts hF hP hk hk15 hchain hmatch ht0 hT
    rw [exp_append, exp_append, exp_single, exp_single] at hts
    rcases afterG_spec h1 hm hd with h3 | ⟨_, h3⟩
    · refine False.elim (bad'_suffix (by omega) hk15 hchain hmatch h3 hlast ?_)
      exact ⟨expandMacroList pre ++ expandSym (p.k - 4) 2 t0, by rw [hts]; simp⟩
    · rcases h3 with h4 | h3
      · refine (h2 (List.replicate (m - 2) (0, 4)) ?_).elim
        refine ⟨expandMacroList pre, [], ?_⟩
        have h5 : List.replicate m ((0 : Nat), (4 : Nat)) = List.replicate 2 (0, 4) ++ List.replicate (m - 2) (0, 4) := by
          rw [← List.replicate_add]; congr 1; have := Nat.le_of_ble_eq_true h4; omega
        rw [hts, h5]; simp only [List.append_assoc, List.append_nil]
      · exact end_le h3 hf hsc
  | @irr pre _ v z gs hu hsuf hsc hsc2 =>
    rw [exp_append, exp_single] at hts
    rcases afterG_spec hP.irr hm hd with h3 | ⟨_, h3⟩
    · refine False.elim (bad'_suffix (by omega) hk15 hchain hmatch h3 hlast ?_)
      exact ⟨expandMacroList pre, by rw [hts]; simp⟩
    · rcases h3 with h3 | h3
      · simp at h3
      · exact end_le h3 hf hsc2
  | @std pre m0 _ v z gs hm0 hu hsuf hsc =>
    have hsuf' : rawL p.k gs ++ stream p.k ((p.k - 3) * z + 1) ++ List.replicate m (0, 4) <:+ ts := by
      obtain ⟨y, hy⟩ := hsuf
      exact ⟨y, by rw [hts, ← hy]; simp [List.append_assoc]⟩
    have hcap := std_cap hk hu ((List.prefix_append _ _).isInfix.trans hsuf'.isInfix) hsc
    have h1 := hP.letter m0 (by omega) 2 (by omega) 4 (by omega) (by omega)
    unfold LazyEval.letterOk at h1
    simp only [isStd_iff.mpr ⟨rfl, rfl, hm0⟩, ↓reduceIte] at h1
    rcases afterG_spec h1 hm hd with h3 | ⟨_, h3⟩
    · rw [exp_append, exp_single] at hts
      refine False.elim (bad'_suffix (by omega) hk15 hchain hmatch h3 hlast ?_)
      exact ⟨expandMacroList pre, by rw [hts]; simp⟩
    · rcases h3 with h3 | h3
      · simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h3
        obtain ⟨rfl, hm4⟩ := h3
        by_cases h4 : m = p.k - 4
        · have h5 := stream_full p.k z (p.k - 4) (le_refl _) (by omega)
          have h6 : (p.k - 3) * z + 1 + (p.k - 4) = (p.k - 3) * (z + 1) := by
            rw [Nat.mul_succ]; omega
          rw [h6] at h5
          rw [List.append_assoc, h4, h5] at hsuf'
          have h7 := hu.cap hsuf'.isInfix
          rw [Nat.mul_div_cancel_left _ (by omega)] at h7
          push_cast at h7
          rw [h4, hP.w_perfect]; linarith
        · have h5 := w_mono p (show m ≤ p.k - 5 by omega) 2
          have h6 := hP.neg
          linarith
      · exact end_le h3 hf hcap

end Sim

/-- Reading the letters `rem` one by one. -/
theorem simulate {p : P} {T : Pot} {C : List Ctx} (hP : PairFacts p T) (hk : 8 ≤ p.k)
    (hk15 : p.k ≤ 15) (hcol : wordCollides p.k (List.replicate (p.k - 2) (0, 4)) = true)
    {L : List (List (List Nat))} (hchain : S.IsWChain p.k L) {ts : List (Nat × Nat)}
    (hF : CtxFacts p C ts) (hmatch : MatchesWord p.k ts L) :
    ∀ (rem done : List (Nat × Nat × Nat)) (tl : List (Nat × Nat)) (f : Nat) (sc : Int),
      ts = expandMacroList done ++ expandMacroList rem ++ tl →
      (∀ x ∈ rem, ¬ (x.2.1 = 0 ∧ x.2.2 = 4) ∧ x.2.2 < 5) →
      Inv p T C ts done f sc →
      ∀ f_end, walkF f ((expandMacroList rem).map Prod.fst) = some f_end →
      Inv p T C ts (done ++ rem) f_end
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
      have hstep := step hF hP hk hk15 hchain hmatch hinv hts1 (by omega) hd hcur.2 hcur.1 h2
      rw [h1] at hstep
      have hts2 : ts = expandMacroList (done ++ [(m, d, t)]) ++ expandMacroList rest ++ tl := by
        rw [hts1, exp_append, exp_single]; simp [List.append_assoc]
      have hfin := simulate hP hk hk15 hcol hchain hF hmatch rest (done ++ [(m, d, t)]) tl nf _ hts2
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

/-- After every context all continuations are covered, in every chain. -/
def Searched (p : P) (C : List Ctx) : Prop :=
  ∀ L : List (List (List Nat)), S.IsWChain p.k L → ∀ ts : List (Nat × Nat), MatchesWord p.k ts L →
    ∀ c ∈ C, Good p C ts c.G c.w.reverse 0

/-- The window bound for every chain, from the checks. -/
theorem wstatement {p : P} {T : Pot} {C : List Ctx} (hk : 8 ≤ p.k) (hk15 : p.k ≤ 15)
    (hc : p.cn ≤ p.q * (p.k - 5)) (hcol : wordCollides p.k (List.replicate (p.k - 2) (0, 4)) = true)
    (h1 : LazyEval.pairsOk p T = true) (h2 : rootOk p C = true) (h3 : Searched p C) :
    S.WStatement p.k p.cn p.bn p.q := by
  have hP := pairFacts hk hc h1
  intro L hchain hwin
  have hLne : L ≠ [] := by
    obtain ⟨x, rest, hne, _⟩ := hwin.first_partial
    intro h0; rw [h0] at hne; simp [S.wdef] at hne
  obtain ⟨ts, d_last, hwdef, ht5, hmatch⟩ := extract_transitions (by omega) hk15 L hLne hchain
  have hF : CtxFacts p C ts := ctxFacts (h3 L hchain ts hmatch) h2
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
      have hsim := simulate hP hk hk15 hcol hchain hF hmatch ms [] (List.replicate mt (0, 4)) 1 (start p)
        (by simpa [expandMacroList] using hts) hms .start f_end hwf
      have hmt : mt ≤ p.k - 3 :=
        m_le_of_no_km2 (by omega) hk15 hchain hmatch hcol ⟨expandMacroList ms, [], by rw [hts]; simp⟩
      have hfin := finish hF hP hk hk15 hchain hmatch (d := d_last) hsim (by simpa using hts)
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
theorem covers_length_ge {p : P} {T : Pot} {C : List Ctx} (hk : 8 ≤ p.k) (hk15 : p.k ≤ 15)
    (hc : p.cn ≤ p.q * (p.k - 5)) (hcol : wordCollides p.k (List.replicate (p.k - 2) (0, 4)) = true)
    (hcond : ConditionsC p.k p.cn p.bn p.q) (h1 : LazyEval.pairsOk p T = true) (h2 : rootOk p C = true)
    (h3 : Searched p C) :
    ∀ w : List (Fin p.k), Covers w → boundC p.k p.cn p.bn p.q ≤ w.length :=
  covers_length_ge_boundC_of_model (by omega) hcond
    (modelStatement_of_wstatement (wstatement hk hk15 hc hcol h1 h2 h3))

theorem covers_length_ge_of_check {p : P} {T : Pot} {C : List Ctx} {cut : Nat} (hk : 8 ≤ p.k) (hk15 : p.k ≤ 15)
    (hc : p.cn ≤ p.q * (p.k - 5)) (hcol : wordCollides p.k (List.replicate (p.k - 2) (0, 4)) = true)
    (hcond : ConditionsC p.k p.cn p.bn p.q) (h : LazyEval.check p T C cut = true) :
    ∀ w : List (Fin p.k), Covers w → boundC p.k p.cn p.bn p.q ≤ w.length := by
  unfold LazyEval.check at h
  simp only [Bool.and_eq_true] at h
  exact covers_length_ge hk hk15 hc hcol hcond h.1.1 h.1.2
    fun _ hchain _ hmatch => search_spec hk hk15 hchain hmatch h.2

end SuperpermLowerBounds.Tropic.Lazy

#print axioms SuperpermLowerBounds.Tropic.Lazy.covers_length_ge_of_check
