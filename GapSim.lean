import GapSound

/-!
# From a successful check to the lower bound

The chain is read letter by letter. After a letter of the long memory the state is a node `u` of the
trie and the number `z` of perfect sections since then; after any other letter only the letter itself
and the window flag are remembered.
-/

namespace SuperpermLowerBounds.Tropic.Gap

open Hunter PreimageChain SuperpermutationBounds S ChainC
open GapEval

theorem isStd_iff {k m d t : Nat} : isStd k m d t = true ↔ d = 2 ∧ t = 4 ∧ m ≤ k - 4 := by
  unfold isStd
  simp [Nat.ble_eq, and_assoc]

theorem afterOk_spec {p : P} {T : Pot} {a : Nat × Nat × Nat} {x : Int} {f : Nat} {std : Bool}
    (h : afterOk p T a x f std = true) {m d : Nat} (hm : m < p.k - 2) (hd : d < p.k - 1) :
    bad' p.k a m d = true ∨
      ((∀ t < 5, (d = 0 ∧ t = 4) ∨ (std = true ∧ isStd p.k m d t = true) ∨ stepOk p T x f m d t = true ∨
        badS p.k a m d t = true) ∧
      ((std = true ∧ d = 2 ∧ m ≤ p.k - 4) ∨ endOk p x f m d = true)) := by
  unfold afterOk at h
  have h1 := allBelow_spec (allBelow_spec h m hm) d hd
  rcases Bool.or_eq_true_iff.mp h1 with h2 | h2
  · refine Or.inr ?_
    rw [Bool.and_eq_true] at h2
    refine ⟨fun t ht => ?_, ?_⟩
    · have h3 := allBelow_spec h2.1 t ht
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h3
      tauto
    · have h3 := h2.2
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h3
      tauto
  · exact Or.inl h2

theorem exp_append (a b : List (Nat × Nat × Nat)) :
    expandMacroList (a ++ b) = expandMacroList a ++ expandMacroList b := by
  simp [expandMacroList]

theorem exp_single (m d t : Nat) : expandMacroList [(m, d, t)] = expandSym m d t := by
  simp [expandMacroList]

/-- What is known after the letters `done`, with window flag `f` and score `sc`. -/
inductive Inv (p : P) (T : Pot) (D : Data) : List (Nat × Nat × Nat) → Nat → Int → Prop where
  | start : Inv p T D [] 1 (start p)
  | std {pre : List (Nat × Nat × Nat)} {m : Nat} {sc : Int} {u z : Nat} {gs : List Nat} :
      m ≤ p.k - 4 → Rep D u gs →
      rawW p.k gs ++ stream p.k ((p.k - 3) * z + 1) <:+ expandMacroList (pre ++ [(m, 2, 4)]) →
      sc ≤ (D.VA u : Int) + 2 * (p.cn : Int) * (z : Int) →
      Inv p T D (pre ++ [(m, 2, 4)]) 2 sc
  | other {pre : List (Nat × Nat × Nat)} {m d t f : Nat} {sc x : Int} :
      m < p.k - 2 → d < p.k - 1 → t < 5 → ¬ (d = 0 ∧ t = 4) → isStd p.k m d t = false → f < 3 →
      T.at (ix p.k m d t f) = some x → sc ≤ x →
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
theorem land {p : P} {T : Pot} {D : Data} (hF : NodeFacts p D) (hk : 6 ≤ p.k)
    {done : List (Nat × Nat × Nat)} {f m d t : Nat} {x sc : Int}
    (hs : stepOk p T x f m d t = true) (hsc : sc ≤ x) (hm : m < p.k - 2) (hd : d < p.k - 1) (ht : t < 5)
    (hdt : ¬ (d = 0 ∧ t = 4)) (hf : nxF f m d ≠ 3) :
    Inv p T D (done ++ [(m, d, t)]) (nxF f m d) (sc + w p m d) := by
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
    refine Inv.std (u := 0) (z := 0) (gs := []) hm4 .root ?_ ?_
    · rw [exp_append, exp_single]
      refine ⟨expandMacroList done ++ List.replicate m (0, 4), ?_⟩
      simp [rawW, stream, expandSym]
    · rw [hF.V0]; push_cast; linarith
  · have hst' : isStd p.k m d t = false := by simpa using hst
    simp only [hst', Bool.false_eq_true, ↓reduceIte] at hs
    cases hT : T.at (ix p.k m d t (nxF f m d)) with
    | none => rw [hT] at hs; simp [le?] at hs
    | some y =>
      rw [hT] at hs
      simp only [le?, decide_eq_true_eq] at hs
      exact Inv.other hm hd ht hdt hst' (nxF_lt hf) hT (by linarith)

theorem end_le {p : P} {f m d : Nat} {x sc : Int} (h : endOk p x f m d = true) (hf : nxF f m d = 2)
    (hsc : sc ≤ x) : sc + w p m d ≤ (p.bn : Int) := by
  unfold endOk at h
  simp only [hf, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at h
  linarith

structure PairFacts (p : P) (T : Pot) : Prop where
  start_step : ∀ d < p.k - 1, ∀ t < 5, ¬ (d = 0 ∧ t = 4) → stepOk p T (start p) 1 0 d t = true
  start_end : ∀ d < p.k - 1, endOk p (start p) 1 0 d = true
  letter : ∀ m < p.k - 2, ∀ d < p.k - 1, ∀ t < 5, ¬ (d = 0 ∧ t = 4) → letterOk p T m d t = true
  w_perfect : w p (p.k - 4) 2 = 2 * (p.cn : Int)
  back : (p.bn : Int) + w p (p.k - 6) 2 ≤ 2 * (p.cn : Int)
  neg : w p (p.k - 5) 2 ≤ 0

theorem pairFacts {p : P} {T : Pot} (hk : 6 ≤ p.k) (hc : p.cn ≤ p.q * (p.k - 5)) (h : pairsOk p T = true) :
    PairFacts p T := by
  unfold pairsOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  unfold startOk at h1
  refine ⟨fun d hd t ht hdt => ?_, fun d hd => ?_, fun m hm d hd t ht hdt => ?_, ?_, h3, h4⟩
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
  · have hle : p.cn ≤ p.q * (p.k - 3) := hc.trans (Nat.mul_le_mul_left _ (by omega))
    have h5 : ((p.k - 4 : Nat) : Int) = ((p.k - 3 : Nat) : Int) - 1 := by omega
    unfold w P.A
    rw [Nat.cast_sub hle, h5]; push_cast; ring

section Sim

variable {p : P} {T : Pot} {D : Data} (hF : NodeFacts p D) (hP : PairFacts p T) (hk : 6 ≤ p.k)
  (hk15 : p.k ≤ 15) {L : List (List (List Nat))} (hchain : S.IsWChain p.k L) {ts : List (Nat × Nat)}
  (hmatch : MatchesWord p.k ts L)

include hF hP hk hk15 hchain hmatch

omit hP in
/-- After a section the score is at most `bn`. -/
theorem std_cap {u z : Nat} {gs : List Nat} {sc : Int} (hu : Rep D u gs)
    (hinf : rawW p.k gs ++ stream p.k ((p.k - 3) * z + 1) <:+: ts)
    (hsc : sc ≤ (D.VA u : Int) + 2 * (p.cn : Int) * (z : Int)) : sc ≤ (p.bn : Int) := by
  have hl := lim_spec hF (by omega) hk15 hchain hmatch (mu gs) u gs _ (le_refl _) hu hinf
  have hz : z ≤ D.limA u / (p.k - 3) := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
  have hc := hF.cap u (hu.lt hF.pos)
  have h1 : 2 * p.cn * z ≤ 2 * p.cn * (D.limA u / (p.k - 3)) := Nat.mul_le_mul_left _ hz
  have h2 : ((D.VA u + 2 * p.cn * z : Nat) : Int) ≤ (p.bn : Int) := by exact_mod_cast (by omega)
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
    exact land hF hk (hP.start_step d hd t ht hdt) (le_refl _) hm hd ht hdt hf
  | @other pre m0 d0 t0 _ _ x hm0 hd0 ht0 hdt0 hst0 hf3 hT hsc =>
    have h1 := hP.letter m0 hm0 d0 hd0 t0 ht0 hdt0
    unfold letterOk at h1
    simp only [hst0, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := allBelow_spec h1 f hf3
    simp only [hT] at h2
    rw [exp_append, exp_single] at hts
    rcases afterOk_spec h2 hm hd with h3 | ⟨h3, _⟩
    · refine False.elim (bad'_infix (by omega) hk15 hchain hmatch h3 (t := t) ?_)
      exact ⟨expandMacroList pre, tl, by rw [hts]; simp [expandSym]⟩
    · rcases h3 t ht with h4 | h4 | h4 | h4
      · exact absurd h4 hdt
      · simp at h4
      · exact land hF hk h4 hsc hm hd ht hdt hf
      · refine False.elim (badS_infix (by omega) hk15 hchain hmatch h4 ?_)
        exact ⟨expandMacroList pre, tl, by rw [hts]; simp⟩
  | @std pre m0 _ u z gs hm0 hu hsuf hsc =>
    have hinf0 : ∀ l : List (Nat × Nat), l <+: expandSym m d t →
        rawW p.k gs ++ stream p.k ((p.k - 3) * z + 1) ++ l <:+: ts := by
      rintro l ⟨l', hl'⟩
      obtain ⟨y, hy⟩ := hsuf
      refine ⟨y, l' ++ tl, ?_⟩
      rw [hts, ← hy, ← hl']; simp [List.append_assoc]
    have hcap := std_cap hF hk hk15 hchain hmatch hu (by simpa using hinf0 [] List.nil_prefix) hsc
    by_cases hst : isStd p.k m d t = true
    · obtain ⟨rfl, rfl, hm4⟩ := isStd_iff.mp hst
      have h2 : nxF 2 m 2 = 2 := by unfold nxF; simp
      rw [h2]
      have hq : (0 : Int) ≤ (p.q : Int) := Int.natCast_nonneg _
      have hk4 : ((p.k - 4 : Nat) : Int) = (p.k : Int) - 4 := by omega
      by_cases h4 : m = p.k - 4
      · -- one more perfect section
        refine Inv.std (u := u) (z := z + 1) (gs := gs) hm4 hu ?_ ?_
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
      · by_cases h5 : m = p.k - 5
        · -- a short section closes the gap
          have hsw : stream p.k ((p.k - 3) * z + 1) ++ List.replicate m (0, 4) =
              stream p.k ((p.k - 3) * z + (p.k - 4)) := by
            rw [stream_full p.k z m (by omega) (by omega)]
            congr 1; omega
          have hlim := lim_spec hF (by omega) hk15 hchain hmatch (mu gs) u gs
            ((p.k - 3) * z + (p.k - 4)) (le_refl _) hu (by
              rw [← hsw, ← List.append_assoc]
              exact hinf0 _ ⟨[(2, 4)], rfl⟩)
          have hz : z ≤ D.limA u / (p.k - 3) :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
          obtain ⟨gs', hu', hgs'⟩ := go_spec (D := D) z fuel u gs hu
            (fun v gsv hv _ hv0 => failOk_all hF.fail_eq (mu gsv) v gsv hv (le_refl _) hv0)
          have he := hF.edge u (hu.lt hF.pos) z (by omega) (by omega) (hu'.lt hF.pos)
          refine Inv.std (u := D.go z fuel u) (z := 0) (gs := gs') hm4 hu' ?_ ?_
          · obtain ⟨y, hy⟩ := hsuf
            obtain ⟨y', hy'⟩ := hgs'.raw (k := p.k)
            refine ⟨y ++ y', ?_⟩
            rw [exp_append (pre ++ [(m0, 2, 4)]), ← hy, exp_single, expandSym]
            rw [rawW_append, rawW_single] at hy'
            calc y ++ y' ++ (rawW p.k gs' ++ stream p.k ((p.k - 3) * 0 + 1))
                = y ++ (y' ++ rawW p.k gs') ++ [(2, 4)] := by simp [stream, List.append_assoc]
              _ = y ++ (rawW p.k gs ++ (stream p.k ((p.k - 3) * z + 1) ++ List.replicate m (0, 4)))
                    ++ [(2, 4)] := by rw [hy', hsw]
              _ = _ := by simp [List.append_assoc]
          · have h6 : w p m 2 = 2 * (p.cn : Int) - 2 * (p.q : Int) := by
              have h7 := hP.w_perfect
              have h8 : ((m : Nat) : Int) = ((p.k - 4 : Nat) : Int) - 1 := by omega
              unfold w at h7 ⊢
              rw [h8]; linarith
            have h9 : ((D.VA u + 2 * p.cn * (z + 1) : Nat) : Int) ≤
                ((D.VA (D.go z fuel u) + 2 * p.q : Nat) : Int) := by exact_mod_cast he
            push_cast at h9 ⊢
            rw [h6]; linarith
        · -- two or more pieces lost
          refine Inv.std (u := 0) (z := 0) (gs := []) hm4 .root ?_ ?_
          · rw [exp_append (pre ++ [(m0, 2, 4)]), exp_single]
            refine ⟨expandMacroList (pre ++ [(m0, 2, 4)]) ++ List.replicate m (0, 4), ?_⟩
            simp [rawW, stream, expandSym]
          · rw [hF.V0]
            have h6 := w_mono p (show m ≤ p.k - 6 by omega) 2
            have h7 := hP.back
            push_cast; linarith
    · have h1 := hP.letter m0 (by omega) 2 (by omega) 4 (by omega) (by omega)
      unfold letterOk at h1
      simp only [isStd_iff.mpr ⟨rfl, rfl, hm0⟩, ↓reduceIte] at h1
      rw [exp_append, exp_single] at hts
      rcases afterOk_spec h1 hm hd with h3 | ⟨h3, _⟩
      · refine False.elim (bad'_infix (by omega) hk15 hchain hmatch h3 (t := t) ?_)
        exact ⟨expandMacroList pre, tl, by rw [hts]; simp [expandSym]⟩
      · rcases h3 t ht with h4 | h4 | h4 | h4
        · exact absurd h4 hdt
        · exact absurd h4.2 hst
        · exact land hF hk h4 hcap hm hd ht hdt hf
        · refine False.elim (badS_infix (by omega) hk15 hchain hmatch h4 ?_)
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
    have h1 := hP.letter m0 hm0 d0 hd0 t0 ht0 hdt0
    unfold letterOk at h1
    simp only [hst0, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := allBelow_spec h1 f hf3
    simp only [hT] at h2
    rw [exp_append, exp_single] at hts
    rcases afterOk_spec h2 hm hd with h3 | ⟨_, h3⟩
    · refine False.elim (bad'_suffix (by omega) hk15 hchain hmatch h3 hlast ?_)
      exact ⟨expandMacroList pre, by rw [hts]; simp⟩
    · rcases h3 with h3 | h3
      · simp at h3
      · exact end_le h3 hf hsc
  | @std pre m0 _ u z gs hm0 hu hsuf hsc =>
    have hsuf' : rawW p.k gs ++ stream p.k ((p.k - 3) * z + 1) ++ List.replicate m (0, 4) <:+ ts := by
      obtain ⟨y, hy⟩ := hsuf
      exact ⟨y, by rw [hts, ← hy]; simp [List.append_assoc]⟩
    have hcap := std_cap hF hk hk15 hchain hmatch hu
      ((List.prefix_append _ _).isInfix.trans hsuf'.isInfix) hsc
    have h1 := hP.letter m0 (by omega) 2 (by omega) 4 (by omega) (by omega)
    unfold letterOk at h1
    simp only [isStd_iff.mpr ⟨rfl, rfl, hm0⟩, ↓reduceIte] at h1
    rcases afterOk_spec h1 hm hd with h3 | ⟨_, h3⟩
    · rw [exp_append, exp_single] at hts
      refine False.elim (bad'_suffix (by omega) hk15 hchain hmatch h3 hlast ?_)
      exact ⟨expandMacroList pre, by rw [hts]; simp⟩
    · rcases h3 with ⟨_, rfl, hm4⟩ | h3
      · by_cases h4 : m = p.k - 4
        · have h5 := stream_full p.k z (p.k - 4) (le_refl _) (by omega)
          have h6 : (p.k - 3) * z + 1 + (p.k - 4) = (p.k - 3) * (z + 1) := by
            rw [Nat.mul_succ]; omega
          rw [h6] at h5
          rw [List.append_assoc, h4, h5] at hsuf'
          have hl := lim_spec hF (by omega) hk15 hchain hmatch (mu gs) u gs _ (le_refl _) hu hsuf'.isInfix
          have hz : z + 1 ≤ D.limA u / (p.k - 3) :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
          have hc := hF.cap u (hu.lt hF.pos)
          have h7 : 2 * p.cn * (z + 1) ≤ 2 * p.cn * (D.limA u / (p.k - 3)) := Nat.mul_le_mul_left _ hz
          have h8 : ((D.VA u + 2 * p.cn * (z + 1) : Nat) : Int) ≤ (p.bn : Int) := by exact_mod_cast (by omega)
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
theorem simulate {p : P} {T : Pot} {D : Data} (hF : NodeFacts p D) (hP : PairFacts p T) (hk : 6 ≤ p.k)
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
      have hstep := step hF hP hk hk15 hchain hmatch hinv hts1 (by omega) hd hcur.2 hcur.1 h2
      rw [h1] at hstep
      have hts2 : ts = expandMacroList (done ++ [(m, d, t)]) ++ expandMacroList rest ++ tl := by
        rw [hts1, exp_append, exp_single]; simp [List.append_assoc]
      have hfin := simulate hF hP hk hk15 hcol hchain hmatch rest (done ++ [(m, d, t)]) tl nf _ hts2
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
theorem wstatement_of_check {p : P} {T : Pot} {D : Data} (hk : 6 ≤ p.k) (hk15 : p.k ≤ 15)
    (hc : p.cn ≤ p.q * (p.k - 5)) (hcol : wordCollides p.k (List.replicate (p.k - 2) (0, 4)) = true)
    (h : check p T D = true) : S.WStatement p.k p.cn p.bn p.q := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  have hP := pairFacts hk hc h.1.1
  have hF := nodeFacts h.1.2 h.2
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
      have hsim := simulate hF hP hk hk15 hcol hchain hmatch ms [] (List.replicate mt (0, 4)) 1 (start p)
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
theorem covers_length_ge_of_check {p : P} {T : Pot} {D : Data} (hk : 6 ≤ p.k) (hk15 : p.k ≤ 15)
    (hc : p.cn ≤ p.q * (p.k - 5)) (hcol : wordCollides p.k (List.replicate (p.k - 2) (0, 4)) = true)
    (hcond : ConditionsC p.k p.cn p.bn p.q) (h : check p T D = true) :
    ∀ w : List (Fin p.k), Covers w → boundC p.k p.cn p.bn p.q ≤ w.length :=
  covers_length_ge_boundC_of_model (by omega) hcond
    (modelStatement_of_wstatement (wstatement_of_check hk hk15 hc hcol h))

end SuperpermLowerBounds.Tropic.Gap

#print axioms SuperpermLowerBounds.Tropic.Gap.covers_length_ge_of_check
