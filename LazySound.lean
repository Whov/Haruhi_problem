import LazyTable

/-!
# Soundness of the search behind a few contexts

`Good` says what a successful search shows about a word of letters; `ext_spec` proves it from the program.
-/

namespace SuperpermLowerBounds.Tropic.Lazy

open Hunter PreimageChain SuperpermutationBounds S ChainC
open GapEval (P stream walk)
open LazyEval
open SuperpermLowerBounds.Tropic.Gap (gpieceAdvance_eq walk_eq walk_append stream_length stream_succ stream_add_mul stream_prefix
  stream_full stream_door stream_def_le)

/-! ### Words of letters -/

/-- The pieces of a word of letters. -/
def rawL (k : Nat) (gs : List Nat) : List (Nat × Nat) := gs.flatMap (lpieces k)

theorem rawL_append (k : Nat) (a b : List Nat) : rawL k (a ++ b) = rawL k a ++ rawL k b := by simp [rawL]

theorem rawL_single (k l : Nat) : rawL k [l] = lpieces k l := by simp [rawL]

/-- `a` is empty, or it is an end of `b` whose first letter may begin with fewer perfect sections. -/
def Suf (a b : List Nat) : Prop :=
  a = [] ∨ ∃ pre g g' r, b = pre ++ g :: r ∧ a = g' :: r ∧ g' ≤ g ∧ g' % 4 = g % 4

theorem Suf.refl (a : List Nat) : Suf a a := by
  cases a with
  | nil => exact Or.inl rfl
  | cons g r => exact Or.inr ⟨[], g, g, r, rfl, rfl, le_refl _, rfl⟩

theorem Suf.append {a b : List Nat} (h : Suf a b) (g : Nat) : Suf (a ++ [g]) (b ++ [g]) := by
  rcases h with rfl | ⟨pre, x, x', r, rfl, rfl, hx, hy⟩
  · exact Or.inr ⟨b, g, g, [], rfl, rfl, le_refl _, rfl⟩
  · exact Or.inr ⟨pre, x, x', r ++ [g], by simp, by simp, hx, hy⟩

theorem pieces_cut {k x x' : Nat} (h : x' ≤ x) (hm : x' % 4 = x % 4) : lpieces k x' <:+ lpieces k x := by
  have h1 : (k - 3) * (x / 4) = (k - 3) * (x / 4 - x' / 4) + (k - 3) * (x' / 4) := by
    rw [← Nat.mul_add]; congr 1; omega
  refine ⟨stream k ((k - 3) * (x / 4 - x' / 4)), ?_⟩
  unfold lpieces kind
  rw [hm, h1]
  split_ifs
  · rw [Nat.add_assoc, stream_add_mul k _ ((k - 3) * (x' / 4) + 1), List.append_assoc]
  · rw [Nat.add_assoc, stream_add_mul k _ ((k - 3) * (x' / 4) + (k - 4 - x % 4))]

theorem Suf.raw {k : Nat} {a b : List Nat} (h : Suf a b) : rawL k a <:+ rawL k b := by
  rcases h with rfl | ⟨pre, x, x', r, rfl, rfl, hx, hy⟩
  · exact List.nil_suffix
  · obtain ⟨l, hl⟩ := pieces_cut (k := k) hx hy
    refine ⟨rawL k pre ++ l, ?_⟩
    rw [rawL_append]
    simp only [rawL, List.flatMap_cons]
    rw [← hl]
    simp only [List.append_assoc]

/-- The pieces after the letters `gs`, `z` perfect sections and `i` pieces of a section. -/
def W (k : Nat) (gs : List Nat) (z i : Nat) : List (Nat × Nat) :=
  rawL k gs ++ if i < k - 3 then stream k ((k - 3) * z + i)
    else stream k ((k - 3) * z + 1) ++ if i = k - 3 then [] else (1, 4) :: List.replicate (i - (k - 2)) (0, 4)

theorem dOf_eq (k i : Nat) : dOf k i = if i = 0 then 2 else if i = k - 3 then 1 else 0 := by
  unfold dOf; simp only [beq_iff_eq]

theorem dOf_le (k i : Nat) : dOf k i ≤ 2 := by rw [dOf_eq]; split_ifs <;> omega

theorem stream_next {k z i : Nat} (hi : i < k - 3) :
    stream k ((k - 3) * z + i + 1) = stream k ((k - 3) * z + i) ++ [(dOf k i, 4)] := by
  rw [stream_succ, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, dOf_eq]
  have : i ≠ k - 3 := by omega
  simp [this]

theorem W_lt {k z i : Nat} (gs : List Nat) (hi : i < k - 3) :
    W k gs z i = rawL k gs ++ stream k ((k - 3) * z + i) := by
  unfold W; simp [hi]

theorem W_eq (k z : Nat) (gs : List Nat) : W k gs z (k - 3) = rawL k gs ++ stream k ((k - 3) * z + 1) := by
  unfold W; simp

theorem W_gt {k z i : Nat} (gs : List Nat) (hi : k - 3 < i) :
    W k gs z i = rawL k gs ++ (stream k ((k - 3) * z + 1) ++ (1, 4) :: List.replicate (i - (k - 2)) (0, 4)) := by
  have h1 : ¬ i < k - 3 := by omega
  have h2 : i ≠ k - 3 := by omega
  unfold W; simp [h1, h2]

theorem W_step {k z i : Nat} (gs : List Nat) (hi : i + 1 < k - 3) : W k gs z (i + 1) = W k gs z i ++ [(dOf k i, 4)] := by
  rw [W_lt gs hi, W_lt gs (by omega), ← Nat.add_assoc, stream_next (by omega), List.append_assoc]

theorem W_wrap {k z i : Nat} (gs : List Nat) (hi : i + 1 = k - 3) :
    W k gs (z + 1) 0 = W k gs z i ++ [(dOf k i, 4)] := by
  rw [W_lt gs (by omega), W_lt gs (by omega), List.append_assoc, ← stream_next (by omega), Nat.mul_succ, Nat.add_assoc _ i 1,
    hi, Nat.add_zero]

theorem W_irr {k z : Nat} (gs : List Nat) (hk : 8 ≤ k) : W k gs z (k - 3) = W k gs z 0 ++ [(dOf k 0, 4)] := by
  rw [W_eq, W_lt gs (by omega), List.append_assoc, ← stream_next (by omega), Nat.add_zero]

theorem W_irr_step {k z i : Nat} (gs : List Nat) (hk : 8 ≤ k) (hi : k - 3 ≤ i) :
    W k gs z (i + 1) = W k gs z i ++ [(dOf k i, 4)] := by
  have h0 : i ≠ 0 := by omega
  rw [W_gt gs (by omega), dOf_eq]
  by_cases h : i = k - 3
  · subst h
    rw [W_eq, show k - 3 + 1 - (k - 2) = 0 by omega]
    simp [h0]
  · rw [W_gt gs (by omega), show i + 1 - (k - 2) = (i - (k - 2)) + 1 by omega, List.replicate_succ']
    simp [h0, h]

theorem W_zero (k : Nat) (gs : List Nat) (hk : 8 ≤ k) : W k gs 0 0 = rawL k gs := by
  rw [W_lt gs (by omega)]; simp [stream]

theorem closeE_cases {k i : Nat} (hk : 8 ≤ k) : closeE k i = 4 ∨ (closeE k i = 3 ∧ i + 7 = 2 * k) ∨
    (closeE k i < 3 ∧ i + 1 + closeE k i = k - 4) := by
  unfold closeE
  simp only [beq_iff_eq, Bool.and_eq_true, Nat.ble_eq]
  split_ifs <;> omega

theorem closeE_small {k i e : Nat} (hk : 8 ≤ k) (he : e < 3) (hi : i + 1 + e = k - 4) : closeE k i = e := by
  unfold closeE
  simp only [beq_iff_eq, Bool.and_eq_true, Nat.ble_eq]
  split_ifs <;> omega

theorem closeE_last {k i : Nat} (hi : i + 7 = 2 * k) : closeE k i = 3 := by
  unfold closeE
  simp [hi]

theorem lpieces_small (k z e : Nat) (he : e < 3) : lpieces k (4 * z + e) = stream k ((k - 3) * z + (k - 4 - e)) := by
  unfold lpieces kind
  rw [show (4 * z + e) % 4 = e by omega, show (4 * z + e) / 4 = z by omega, ite_eq_right (by omega)]

theorem lpieces_irr (k z : Nat) : lpieces k (4 * z + 3) =
    stream k ((k - 3) * z + 1) ++ (1, 4) :: List.replicate (k - 4) (0, 4) := by
  unfold lpieces kind
  rw [show (4 * z + 3) % 4 = 3 by omega, show (4 * z + 3) / 4 = z by omega, ite_eq_left rfl]

theorem W_close {k z i : Nat} (gs : List Nat) (hk : 8 ≤ k) (he : closeE k i ≠ 4) :
    rawL k (gs ++ [4 * z + closeE k i]) = W k gs z i ++ [(dOf k i, 4)] := by
  rw [rawL_append, rawL_single]
  rcases closeE_cases (i := i) hk with h | ⟨h, h1⟩ | ⟨h, h1⟩
  · exact absurd h he
  · rw [h, lpieces_irr]
    rw [← W_irr_step gs hk (by omega), W_gt gs (by omega), show i + 1 - (k - 2) = k - 4 by omega]
  · rw [lpieces_small _ _ _ h, ← W_step gs (by omega), W_lt gs (by omega), show k - 4 - closeE k i = i + 1 by omega]

theorem pieces_def_le (k l : Nat) : ∀ x ∈ lpieces k l, x.1 ≤ 2 := by
  intro x hx
  unfold lpieces at hx
  split_ifs at hx
  · simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hx
    rcases hx with h | rfl | ⟨_, rfl⟩
    · exact stream_def_le _ _ _ h
    · simp
    · simp
  · exact stream_def_le _ _ _ hx

theorem W_def_le (k : Nat) (gs : List Nat) (z i : Nat) : ∀ x ∈ W k gs z i, x.1 ≤ 2 := by
  intro x hx
  unfold W at hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨l, _, h⟩ := List.mem_flatMap.mp h
    exact pieces_def_le _ _ _ h
  · split_ifs at h
    · exact stream_def_le _ _ _ h
    · simp only [List.append_nil] at h
      exact stream_def_le _ _ _ h
    · simp only [List.mem_append, List.mem_cons, List.mem_replicate] at h
      rcases h with h | rfl | ⟨_, rfl⟩
      · exact stream_def_le _ _ _ h
      · simp
      · simp

/-! ### What the search shows -/

/-- A context of `C` takes over after the letters `gs` with gain `b`. -/
def Cov (C : List Ctx) (Gu : Int) (gs : List Nat) (b : Int) : Prop :=
  ∃ c ∈ C, b + c.G ≤ Gu ∧ Suf c.w.reverse gs

/-- In the chain with the pieces `ts`, every way to go on after the letters `gs`, with gain `a` up to there, ends in
a context in time. -/
inductive Good (p : P) (C : List Ctx) (ts : List (Nat × Nat)) (Gu : Int) : List Nat → Int → Prop where
  | mk {gs : List Nat} {a : Int} :
      (∀ n, rawL p.k gs ++ stream p.k n <:+: ts → a + (p.cn : Int) * ((n / (p.k - 3) : Nat) : Int) ≤ Gu) →
      (∀ z e, e < 4 → rawL p.k (gs ++ [4 * z + e]) <:+: ts → ¬ Cov C Gu (gs ++ [4 * z + e]) (a + gain p z e) →
        Good p C ts Gu (gs ++ [4 * z + e]) (a + gain p z e)) → Good p C ts Gu gs a

/-- The letter `4 * z + e` after `gs` is covered. -/
def Nxt (p : P) (C : List Ctx) (ts : List (Nat × Nat)) (Gu : Int) (gs : List Nat) (z e : Nat) (a : Int) : Prop :=
  Cov C Gu (gs ++ [4 * z + e]) (a + gain p z e) ∨ Good p C ts Gu (gs ++ [4 * z + e]) (a + gain p z e)

/-- What is known in the middle of a letter. -/
structure Rest (p : P) (C : List Ctx) (ts : List (Nat × Nat)) (Gu : Int) (gs : List Nat) (z i : Nat) (a : Int) :
    Prop where
  now : i < p.k - 3 → a + (p.cn : Int) * (z : Int) ≤ Gu
  cap : i < p.k - 3 → ∀ n, (p.k - 3) * z + i ≤ n → rawL p.k gs ++ stream p.k n <:+: ts →
    a + (p.cn : Int) * ((n / (p.k - 3) : Nat) : Int) ≤ Gu
  short : i < p.k - 3 → ∀ y e, e < 3 → (p.k - 3) * z + i < (p.k - 3) * y + (p.k - 4 - e) →
    rawL p.k (gs ++ [4 * y + e]) <:+: ts → Nxt p C ts Gu gs y e a
  irr : i < p.k - 3 → ∀ y, (p.k - 3) * z + i ≤ (p.k - 3) * y →
    rawL p.k (gs ++ [4 * y + 3]) <:+: ts → Nxt p C ts Gu gs y 3 a
  mid : p.k - 3 ≤ i → rawL p.k (gs ++ [4 * z + 3]) <:+: ts → Nxt p C ts Gu gs z 3 a

theorem Rest.good {p : P} {C : List Ctx} {ts : List (Nat × Nat)} {Gu : Int} {gs : List Nat} {a : Int} (hk : 8 ≤ p.k)
    (h : Rest p C ts Gu gs 0 0 a) : Good p C ts Gu gs a := by
  refine .mk (fun n hn => h.cap (by omega) n (by simp) hn) fun z e he hinf hc => ?_
  have h1 : Nxt p C ts Gu gs z e a := by
    by_cases h3 : e = 3
    · subst h3; exact h.irr (by omega) z (by simp) hinf
    · exact h.short (by omega) z e (by omega) (by omega) hinf
  exact h1.resolve_left hc

/-- After a piece of a regular section. -/
theorem Rest.run {p : P} {C : List Ctx} {ts : List (Nat × Nat)} {Gu : Int} {gs : List Nat} {z i z' i' : Nat} {a : Int}
    (hk : 8 ≤ p.k) (hi : i < p.k - 3) (hn : (i + 1 = p.k - 3 ∧ z' = z + 1 ∧ i' = 0) ∨ (i + 1 < p.k - 3 ∧ z' = z ∧ i' = i + 1))
    (hc : closeE p.k i ≠ 4 → Nxt p C ts Gu gs z (closeE p.k i) a)
    (hx : i = 0 → rawL p.k (gs ++ [4 * z + 3]) <:+: ts → Nxt p C ts Gu gs z 3 a)
    (h : Rest p C ts Gu gs z' i' a) : Rest p C ts Gu gs z i a := by
  have hi' : i' < p.k - 3 := by omega
  have hm : (p.k - 3) * z' + i' = (p.k - 3) * z + i + 1 := by
    rcases hn with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
    · rw [Nat.mul_succ]; omega
    · omega
  have hcn : (0 : Int) ≤ (p.cn : Int) := Int.natCast_nonneg _
  have hnow : a + (p.cn : Int) * (z : Int) ≤ Gu := by
    have h1 := h.now hi'
    rcases hn with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · push_cast at h1; linarith
    · exact h1
  refine ⟨fun _ => hnow, fun _ n h1 h2 => ?_, fun _ y e he h1 h2 => ?_, fun _ y h1 h2 => ?_, fun h1 => by omega⟩
  · rcases Nat.lt_or_ge ((p.k - 3) * z + i) n with h3 | h3
    · exact h.cap hi' n (by omega) h2
    · obtain rfl : n = (p.k - 3) * z + i := by omega
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
      exact hnow
  · by_cases h3 : (p.k - 3) * z + i + 1 = (p.k - 3) * y + (p.k - 4 - e)
    · have hzy : z = y := by
        rcases Nat.lt_trichotomy z y with h4 | h4 | h4
        · have := Nat.mul_le_mul_left (p.k - 3) (show z + 1 ≤ y from h4)
          rw [Nat.mul_succ] at this; omega
        · exact h4
        · have := Nat.mul_le_mul_left (p.k - 3) (show y + 1 ≤ z from h4)
          rw [Nat.mul_succ] at this; omega
      subst hzy
      have h4 := closeE_small (i := i) hk he (by omega)
      have h5 := hc (by omega)
      rwa [h4] at h5
    · exact h.short hi' y e he (by omega) h2
  · by_cases h3 : (p.k - 3) * z + i = (p.k - 3) * y
    · have h4 : i = 0 := by
        have h5 := congrArg (· % (p.k - 3)) h3
        simp only [Nat.mul_add_mod, Nat.mul_mod_right] at h5
        rwa [Nat.mod_eq_of_lt hi] at h5
      subst h4
      have hzy : z = y := Nat.eq_of_mul_eq_mul_left (show 0 < p.k - 3 by omega) (by omega)
      subst hzy
      exact hx rfl h2
    · exact h.irr hi' y (by omega) h2

theorem sufR_spec : ∀ {w gs : List Nat}, sufR w gs = true → Suf w.reverse gs.reverse
  | [], _, _ => Or.inl rfl
  | [a], b :: s, h => by
    simp only [sufR, Bool.and_eq_true, beq_iff_eq] at h
    exact Or.inr ⟨s.reverse, b, a, [], by simp, by simp, Nat.le_of_ble_eq_true h.1, h.2⟩
  | a :: c :: r, b :: s, h => by
    simp only [sufR, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h2⟩ := h
    have := (sufR_spec h2).append a
    simpa using this
  | [_], [], h => by simp [sufR] at h
  | _ :: _ :: _, [], h => by simp [sufR] at h

theorem coveredL_spec {Gu : Int} {gs : List Nat} {b : Int} : ∀ {C : List Ctx}, coveredL Gu gs b C = true →
    Cov C Gu gs.reverse b
  | [], h => by simp [coveredL] at h
  | c :: r, h => by
    simp only [coveredL, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨c, by simp, h1, sufR_spec h2⟩
    · obtain ⟨c', h1, h2⟩ := coveredL_spec h
      exact ⟨c', by simp [h1], h2⟩

/-- The lists of `A` hold contexts of `C` only. -/
def From (A : Array (List Ctx)) (C : List Ctx) : Prop := ∀ l, ∀ c ∈ A.getD l [], c ∈ C

theorem index_from (C : List Ctx) : From (index C) C := by
  intro l c hc
  unfold index at hc
  by_cases hl : l < 256
  · rw [Array.getD_eq_getD_getElem?] at hc
    simp only [Array.getElem?_map, Array.getElem?_range, hl, ↓reduceIte, Option.map_some, Option.getD_some] at hc
    exact List.mem_of_mem_filter hc
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp; omega)] at hc
    simp at hc

theorem covered_spec {Gu : Int} {gs : List Nat} {b : Int} {A : Array (List Ctx)} {C : List Ctx} (hA : From A C)
    (h : covered Gu gs b A = true) : Cov C Gu gs.reverse b := by
  unfold covered at h
  cases gs with
  | nil => simp at h
  | cons l r =>
    obtain ⟨c, h1, h2⟩ := coveredL_spec h
    exact ⟨c, hA _ _ h1, h2⟩

def JobOk (p : P) (C : List Ctx) (ts : List (Nat × Nat)) (j : Job) : Prop := Good p C ts j.Gu j.gs.reverse j.a

section Chain

variable {p : P} (hk : 8 ≤ p.k) (hk15 : p.k ≤ 15) {L : List (List (List Nat))}
  (hchain : S.IsWChain p.k L) {ts : List (Nat × Nat)} (hmatch : MatchesWord p.k ts L)

include hk hk15 hchain hmatch

theorem no_repeat {w : List (Nat × Nat)} {dl t : Nat} (hw : ∀ x ∈ w, x.1 ≤ 2) (hdl : dl ≤ 2)
    (hinf : w ++ [(dl, t)] <:+: ts) (h : ∃ j < w.length, keyAt p.k w j = keyAt p.k w w.length) : False := by
  obtain ⟨j, hj, he⟩ := h
  obtain ⟨pre, post, rfl⟩ := hinf
  have h1 : MatchesWord p.k ((w ++ [(dl, t)]) ++ post) (L.drop pre.length) := by
    rw [List.append_assoc] at hmatch
    exact matchesWord_drop pre _ L hmatch
  have h2 : MatchesWord p.k (w ++ [(dl, t)]) (L.drop pre.length) := matchesWord_prefix _ post _ h1
  have h3 : MatchesWord p.k w (L.drop pre.length) := matchesWord_prefix _ _ _ h2
  have hc := hchain.infix (drop_infix pre.length L)
  rw [keyAt_len] at he
  have hd : (w.getD j (0, 0)).1 ≤ 2 := by
    rw [List.getD_eq_getElem _ _ hj]; exact hw _ (List.getElem_mem hj)
  refine not_of_key (by omega) hk15 hj hd hdl he hc h3 fun h => ?_
  obtain ⟨_, hl⟩ := matchesWord_piece_len (w ++ [(dl, t)]) _ w.length hc h2 (by simp)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some] at hl
  omega

/-- Where a piece repeats, nothing more follows. -/
theorem Rest.stop {C : List Ctx} {Gu : Int} {gs : List Nat} {z i : Nat} {a : Int} (hi : i + 7 ≤ 2 * p.k)
    (h : ∃ j < (W p.k gs z i).length, keyAt p.k (W p.k gs z i) j = keyAt p.k (W p.k gs z i) (W p.k gs z i).length)
    (ha : a + (p.cn : Int) * (z : Int) ≤ Gu) : Rest p C ts Gu gs z i a := by
  have hno : ¬ W p.k gs z i ++ [(dOf p.k i, 4)] <:+: ts := fun hinf =>
    no_repeat hk hk15 hchain hmatch (W_def_le _ _ _ _) (dOf_le _ _) hinf h
  have hst : i < p.k - 3 → ∀ n l, (p.k - 3) * z + i < n → ¬ rawL p.k gs ++ (stream p.k n ++ l) <:+: ts := by
    intro h1 n l h2 h3
    refine hno (List.IsInfix.trans ?_ h3)
    rw [W_lt gs h1, List.append_assoc, ← stream_next h1]
    exact ((List.prefix_append_right_inj _).mpr ((stream_prefix p.k (by omega)).trans (List.prefix_append _ _))).isInfix
  refine ⟨fun _ => ha, fun h1 n h2 h3 => ?_, fun h1 y e he h2 h3 => ?_, fun h1 y h2 h3 => ?_, fun h1 h2 => ?_⟩
  · rcases Nat.lt_or_ge ((p.k - 3) * z + i) n with h4 | h4
    · exact absurd (by simpa using h3) (hst h1 n [] h4)
    · obtain rfl : n = (p.k - 3) * z + i := by omega
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, Nat.add_zero]
      exact ha
  · rw [rawL_append, rawL_single, lpieces_small _ _ _ he] at h3
    exact absurd (by simpa using h3) (hst h1 _ [] h2)
  · rw [rawL_append, rawL_single, lpieces_irr] at h3
    exact absurd h3 (hst h1 _ _ (by omega))
  · exfalso
    refine hno (List.IsInfix.trans ?_ h2)
    rw [rawL_append, rawL_single, lpieces_irr, ← W_irr_step gs hk h1, W_gt gs (by omega)]
    refine ((List.prefix_append_right_inj _).mpr ((List.prefix_append_right_inj _).mpr ?_)).isInfix
    refine ⟨List.replicate (2 * p.k - 7 - i) (0, 4), ?_⟩
    rw [List.cons_append, ← List.replicate_add]
    congr 2; omega



theorem ext_spec {A : Array (List Ctx)} {C : List Ctx} (hA : From A C) {Gu : Int} :
    ∀ (f d : Nat) (gs : List Nat) (z i x : Nat) (a : Int) (T : Array Nat) (acc : List Job), i + 7 ≤ 2 * p.k →
      x = GapEval.walk p.k (W p.k gs.reverse z i) (TropicEval.idc p.k) →
      TInv p.k (W p.k gs.reverse z i) T →
      (ext p A Gu f d gs z i x a T acc).ok = true →
      (ext p A Gu f d gs z i x a T acc).T = T ∧ (∀ j ∈ acc, j ∈ (ext p A Gu f d gs z i x a T acc).acc) ∧
      ((∀ j ∈ (ext p A Gu f d gs z i x a T acc).acc, JobOk p C ts j) → Rest p C ts Gu gs.reverse z i a)
  | 0, d, gs, z, i, x, a, T, acc, _, _, _, h => by simp [ext] at h
  | f + 1, d, gs, z, i, x, a, T, acc, hi, hx, hT, h => by
    have hkey : keyAt p.k (W p.k gs.reverse z i) (W p.k gs.reverse z i).length = key p.k x := by rw [keyAt_len, ← hx]
    have hfs := find_spec T (key p.k x) (probes p.k) (hash (key p.k x))
    unfold ext at h ⊢
    simp only at h ⊢
    generalize hs : find T (key p.k x) (probes p.k) (hash (key p.k x)) = s at h hfs ⊢
    by_cases hs0 : s = 0
    · subst hs0
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h ⊢
      refine ⟨trivial, fun j hj => hj, fun _ => Rest.stop hk hk15 hchain hmatch hi ?_ h⟩
      obtain ⟨h', h1, h2⟩ := hfs.1 rfl
      obtain ⟨j, hj, he⟩ := hT h' h2
      exact ⟨j, hj, by rw [he, h1, hkey]⟩
    · have hb : (s == 0) = false := by simpa using hs0
      have hfree := hfs.2 hs0
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      -- the state after this piece
      have hx' : GapEval.stepPiece p.k (dOf p.k i) 4 x =
          GapEval.walk p.k (W p.k gs.reverse z i ++ [(dOf p.k i, 4)]) (TropicEval.idc p.k) := by
        rw [walk_succ, ← hx]
      have hT' : TInv p.k (W p.k gs.reverse z i ++ [(dOf p.k i, 4)]) (T.setIfInBounds (s - 1) (key p.k x)) := by
        rw [← hkey]; exact hT.push _ _
      generalize GapEval.stepPiece p.k (dOf p.k i) 4 x = x' at h hx' ⊢
      generalize hTd : T.setIfInBounds (s - 1) (key p.k x) = T' at h hT' ⊢
      -- the part after a letter that ends here
      have hr : ∀ r : Res, r = (if (closeE p.k i == 4) = true then ⟨true, T', acc⟩
            else if covered Gu ((4 * z + closeE p.k i) :: gs) (a + gain p z (closeE p.k i)) A = true then ⟨true, T', acc⟩
            else if (d == 0) = true then
              ⟨true, T', ⟨(4 * z + closeE p.k i) :: gs, a + gain p z (closeE p.k i), Gu⟩ :: acc⟩
            else ext p A Gu f (d - 1) ((4 * z + closeE p.k i) :: gs) 0 0 x' (a + gain p z (closeE p.k i)) T' acc) →
          r.ok = true →
          r.T = T' ∧ (∀ j ∈ acc, j ∈ r.acc) ∧ ((∀ j ∈ r.acc, JobOk p C ts j) → closeE p.k i ≠ 4 →
            Nxt p C ts Gu gs.reverse z (closeE p.k i) a) := by
        intro r hr hok
        by_cases h1 : closeE p.k i = 4
        · have hb1 : (closeE p.k i == 4) = true := by simpa using h1
          rw [ite_eq_left hb1] at hr
          subst hr
          exact ⟨rfl, fun j hj => hj, fun _ h2 => absurd h1 h2⟩
        · have hb1 : ¬ (closeE p.k i == 4) = true := by simpa using h1
          rw [ite_eq_right hb1] at hr
          have hW2 := W_close (z := z) gs.reverse hk h1
          generalize closeE p.k i = e at hr hW2 h1 ⊢
          split_ifs at hr with h2 h3
          · subst hr
            exact ⟨rfl, fun j hj => hj, fun _ _ => Or.inl (by simpa using covered_spec hA h2)⟩
          · subst hr
            refine ⟨rfl, fun j hj => List.mem_cons_of_mem _ hj, fun hj _ => Or.inr ?_⟩
            have := hj _ List.mem_cons_self
            simpa [JobOk] using this
          · rw [hr] at hok ⊢
            have hW3 : W p.k ((4 * z + e) :: gs).reverse 0 0 = W p.k gs.reverse z i ++ [(dOf p.k i, 4)] := by
              rw [W_zero _ _ hk, List.reverse_cons, hW2]
            obtain ⟨h4, h5, h6⟩ := ext_spec hA f (d - 1) ((4 * z + e) :: gs) 0 0 x' _ T' acc (by omega)
              (by rw [hW3]; exact hx') (by rw [hW3]; exact hT') hok
            exact ⟨h4, h5, fun hj _ => Or.inr (by simpa using (h6 hj).good hk)⟩
      generalize hrd : (if (closeE p.k i == 4) = true then _ else _ : Res) = r at h ⊢
      have hr := hr r hrd.symm
      clear hrd
      by_cases hrok : r.ok = true
      swap
      · simp only [hrok, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hrT, hracc, hrg⟩ := hr hrok
      simp only [hrok, ↓reduceIte] at h ⊢
      -- the irregular section that begins here
      have hq : ∀ q : Res, q = (if (i == 0) = true then
            if covered Gu ((4 * z + 3) :: gs) (a + gain p z 3) A = true then r
            else ext p A Gu f d gs z (p.k - 3) x' a r.T r.acc
          else r) → q.ok = true →
          q.T = T' ∧ (∀ j ∈ r.acc, j ∈ q.acc) ∧ ((∀ j ∈ q.acc, JobOk p C ts j) → i = 0 →
            rawL p.k (gs.reverse ++ [4 * z + 3]) <:+: ts → Nxt p C ts Gu gs.reverse z 3 a) := by
        intro q hq hok
        by_cases h1 : i = 0
        · have hb1 : (i == 0) = true := by simpa using h1
          rw [ite_eq_left hb1] at hq
          split_ifs at hq with h2
          · subst hq
            exact ⟨hrT, fun j hj => hj, fun _ _ _ => Or.inl (by simpa using covered_spec hA h2)⟩
          · rw [hq] at hok ⊢
            have hW3 : W p.k gs.reverse z (p.k - 3) = W p.k gs.reverse z i ++ [(dOf p.k i, 4)] := by
              rw [h1]; exact W_irr _ hk
            obtain ⟨h4, h5, h6⟩ := ext_spec hA f d gs z (p.k - 3) x' a r.T r.acc (by omega)
              (by rw [hW3]; exact hx') (by rw [hW3, hrT]; exact hT') hok
            exact ⟨h4.trans hrT, h5, fun hj _ h7 => (h6 hj).mid (le_refl _) h7⟩
        · have hb1 : ¬ (i == 0) = true := by simpa using h1
          rw [ite_eq_right hb1] at hq
          subst hq
          exact ⟨hrT, fun j hj => hj, fun _ h2 => absurd h2 h1⟩
      generalize hqd : (if (i == 0) = true then _ else _ : Res) = q at h ⊢
      have hq := hq q hqd.symm
      clear hqd
      by_cases hqok : q.ok = true
      swap
      · simp only [hqok, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hqT, hqacc, hqg⟩ := hq hqok
      simp only [hqok, ↓reduceIte] at h ⊢
      by_cases h7 : i + 7 = 2 * p.k
      · have hb1 : (i + 7 == 2 * p.k) = true := by simpa using h7
        simp only [hb1, ↓reduceIte] at h ⊢
        refine ⟨by rw [hqT, ← hTd]; exact set_back _ _ _ hfree, fun j hj => hqacc j (hracc j hj), fun hj => ?_⟩
        have h8 := closeE_last h7
        have h9 := hrg (fun j hj' => hj j (hqacc j hj')) (by omega)
        rw [h8] at h9
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ _ => h9⟩
      · have hb1 : (i + 7 == 2 * p.k) = false := by simpa using h7
        simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h1 : i + 1 = p.k - 3
        · have hb2 : (i + 1 == p.k - 3) = true := by simpa using h1
          simp only [hb2, ↓reduceIte] at h ⊢
          have hW3 := W_wrap (z := z) gs.reverse h1
          obtain ⟨h4, h5, h6⟩ := ext_spec hA f d gs (z + 1) 0 x' a q.T q.acc (by omega)
            (by rw [hW3]; exact hx') (by rw [hW3, hqT]; exact hT') h
          refine ⟨by rw [h4, hqT, ← hTd]; exact set_back _ _ _ hfree,
            fun j hj => h5 j (hqacc j (hracc j hj)), fun hj => ?_⟩
          exact Rest.run hk (by omega) (Or.inl ⟨h1, rfl, rfl⟩) (hrg fun j hj' => hj j (h5 j (hqacc j hj')))
            (hqg fun j hj' => hj j (h5 j hj')) (h6 hj)
        · have hb2 : (i + 1 == p.k - 3) = false := by simpa using h1
          simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have hW3 : W p.k gs.reverse z (i + 1) = W p.k gs.reverse z i ++ [(dOf p.k i, 4)] := by
            by_cases h2 : i + 1 < p.k - 3
            · exact W_step _ h2
            · exact W_irr_step _ hk (by omega)
          obtain ⟨h4, h5, h6⟩ := ext_spec hA f d gs z (i + 1) x' a q.T q.acc (by omega)
            (by rw [hW3]; exact hx') (by rw [hW3, hqT]; exact hT') h
          refine ⟨by rw [h4, hqT, ← hTd]; exact set_back _ _ _ hfree,
            fun j hj => h5 j (hqacc j (hracc j hj)), fun hj => ?_⟩
          by_cases h2 : i + 1 < p.k - 3
          · exact Rest.run hk (by omega) (Or.inr ⟨h2, rfl, rfl⟩) (hrg fun j hj' => hj j (h5 j (hqacc j hj')))
              (hqg fun j hj' => hj j (h5 j hj')) (h6 hj)
          · exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega,
              fun _ h9 => (h6 hj).mid (by omega) h9⟩

omit hk hk15 hchain hmatch in
theorem loadW_spec {k : Nat} : ∀ (l w : List (Nat × Nat)) (x : Nat) (T : Array Nat),
    x = GapEval.walk k w (TropicEval.idc k) → TInv k w T →
    (loadW k l x T).1 = GapEval.walk k (w ++ l) (TropicEval.idc k) ∧ TInv k (w ++ l) (loadW k l x T).2
  | [], w, x, T, hx, hT => ⟨by simpa [loadW] using hx, by simpa [loadW] using hT⟩
  | (d, t) :: l, w, x, T, hx, hT => by
    have hT1 : TInv k (w ++ [(d, t)]) (if (find T (key k x) (probes k) (hash (key k x)) == 0) = true then T
        else T.setIfInBounds (find T (key k x) (probes k) (hash (key k x)) - 1) (key k x)) := by
      by_cases hs : (find T (key k x) (probes k) (hash (key k x)) == 0) = true
      · rw [ite_eq_left hs]; exact hT.skip _
      · rw [ite_eq_right hs, hx, ← keyAt_len]; exact hT.push _ _
    rw [show w ++ (d, t) :: l = w ++ [(d, t)] ++ l by simp, loadW]
    exact loadW_spec l (w ++ [(d, t)]) _ _ (by rw [walk_succ, ← hx]) hT1

omit hk hk15 hchain hmatch in
theorem table0_spec (h : Nat) : table0.getD h 0 = 0 := by
  unfold table0
  generalize 32768 = n
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split_ifs <;> rfl

omit hk hk15 hchain hmatch in
theorem load_spec {k : Nat} : ∀ gs : List Nat,
    (load k gs).1 = GapEval.walk k (rawL k gs.reverse) (TropicEval.idc k) ∧ TInv k (rawL k gs.reverse) (load k gs).2
  | [] => by
    rw [load]
    exact ⟨rfl, fun h hne => absurd (table0_spec h) hne⟩
  | g :: r => by
    obtain ⟨h1, h2⟩ := load_spec r
    rw [List.reverse_cons, rawL_append, rawL_single, load]
    exact loadW_spec _ _ _ _ h1 h2

theorem first_spec {A : Array (List Ctx)} {C : List Ctx} (hA : From A C) {cut : Nat} {c : Ctx}
    (h : (first p A cut c).1 = true) (hj : ∀ j ∈ (first p A cut c).2, JobOk p C ts j) : Good p C ts c.G c.w.reverse 0 := by
  obtain ⟨h1, h2⟩ := load_spec (k := p.k) c.w
  rw [← W_zero _ _ hk] at h1 h2
  unfold first at h hj
  generalize fuel p.k = F at h hj
  simp only at h hj
  exact ((ext_spec hk hk15 hchain hmatch hA _ _ _ _ _ _ _ _ _ (by omega) h1 h2 h).2.2 hj).good hk

theorem later_spec {A : Array (List Ctx)} {C : List Ctx} (hA : From A C) {j : Job} (h : later p A j = true) : JobOk p C ts j := by
  obtain ⟨h1, h2⟩ := load_spec (k := p.k) j.gs
  rw [← W_zero _ _ hk] at h1 h2
  unfold later at h
  generalize fuel p.k = F at h
  simp only [Bool.and_eq_true] at h
  refine ((ext_spec hk hk15 hchain hmatch hA _ _ _ _ _ _ _ _ _ (by omega) h1 h2 h.1).2.2 ?_).good hk
  intro x hx
  rw [List.isEmpty_iff.mp h.2] at hx
  simp at hx

omit hk hk15 hchain hmatch in
theorem allPar_spec {α : Type} {f : α → Bool} {l : List α} (h : allPar f l = true) : ∀ a ∈ l, f a = true := by
  unfold allPar at h
  rw [List.all_map, List.all_eq_true] at h
  exact fun a ha => h a ha

/-- After every context the search has covered all continuations. -/
theorem search_spec {C : List Ctx} {cut : Nat} (h : LazyEval.search p C cut = true) :
    ∀ c ∈ C, Good p C ts c.G c.w.reverse 0 := by
  unfold LazyEval.search at h
  simp only [Bool.and_eq_true, List.all_map, List.all_eq_true] at h
  intro c hc
  refine first_spec hk hk15 hchain hmatch (index_from C) (h.1 c hc) fun j hj =>
    later_spec hk hk15 hchain hmatch (index_from C) (allPar_spec h.2 j ?_)
  exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hc, hj⟩

end Chain

end SuperpermLowerBounds.Tropic.Lazy
