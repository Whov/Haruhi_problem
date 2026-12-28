import GapSound
import LazyEval

/-!
# Pieces with the same cyclic order, and the table of pieces
-/

namespace SuperpermLowerBounds.Tropic.Lazy

open Hunter PreimageChain SuperpermutationBounds S ChainC
open GapEval (P stream walk)
open LazyEval
open SuperpermLowerBounds.Tropic.Gap (gpieceAdvance_eq walk_eq walk_append stream_length stream_succ stream_add_mul stream_prefix
  stream_full stream_door stream_def_le)

/-! ### Two pieces with the same cyclic order collide -/

theorem key_rot {k : Nat} (hk : 6 ≤ k) {u v : List Nat} (hu : u.length = k) (hv : v.length = k)
    (hdu : ∀ a ∈ u, a < 16) (hdv : ∀ a ∈ v, a < 16) (h : key k (S.code u) = key k (S.code v)) :
    ∃ i < k - 3, ∃ j < k - 3, pieceAdvance k i (S.code u) = pieceAdvance k j (S.code v) := by
  have hune : u ≠ [] := by intro h0; subst h0; simp at hu; omega
  have hvne : v ≠ [] := by intro h0; subst h0; simp at hv; omega
  obtain ⟨u', a, rfl⟩ : ∃ u' a, u = u' ++ [a] := ⟨_, _, (List.dropLast_append_getLast hune).symm⟩
  obtain ⟨v', b, rfl⟩ : ∃ v' b, v = v' ++ [b] := ⟨_, _, (List.dropLast_append_getLast hvne).symm⟩
  have hu' : u'.length = k - 1 := by simp at hu; omega
  have hv' : v'.length = k - 1 := by simp at hv; omega
  have hdu' : ∀ x ∈ u', x < 16 := fun x hx => hdu x (by simp [hx])
  have hdv' : ∀ x ∈ v', x < 16 := fun x hx => hdv x (by simp [hx])
  have ha : a < 16 := hdu a (by simp)
  have hb : b < 16 := hdv b (by simp)
  unfold key at h
  rw [gpieceAdvance_eq, gpieceAdvance_eq] at h
  generalize hr : k - 2 - place1 (k - 2) (S.code (u' ++ [a]) / 16) = r at h
  generalize hs : k - 2 - place1 (k - 2) (S.code (v' ++ [b]) / 16) = s at h
  have hr' : r ≤ k - 1 := by omega
  have hs' : s ≤ k - 1 := by omega
  rw [pieceAdvance_code (by omega) hu' hdu' ha hr', pieceAdvance_code (by omega) hv' hdv' hb hs'] at h
  have he := code_inj _ _ (by simp [hu', hv'])
    (by intro x hx; simp only [List.mem_append, List.mem_rotate, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hdu' x hx
        · exact ha)
    (by intro x hx; simp only [List.mem_append, List.mem_rotate, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hdv' x hx
        · exact hb) h
  obtain ⟨he1, he2⟩ := List.append_inj' he rfl
  have hab : a = b := by simpa using he2
  subst hab
  have h1 : u' = v'.rotate ((s + (k - 1 - r)) % (k - 1)) := by
    have h2 : (u'.rotate r).rotate (k - 1 - r) = u' := by
      rw [List.rotate_rotate, show r + (k - 1 - r) = u'.length by omega, List.rotate_length]
    rw [← h2, he1, List.rotate_rotate, ← hv', List.rotate_mod]
  generalize (s + (k - 1 - r)) % (k - 1) = t at h1
  have key2 : ∀ i j, i ≤ k - 1 → j ≤ k - 1 → u'.rotate i = v'.rotate j →
      pieceAdvance k i (S.code (u' ++ [a])) = pieceAdvance k j (S.code (v' ++ [a])) := by
    intro i j hi hj hij
    rw [pieceAdvance_code (by omega) hu' hdu' ha hi, pieceAdvance_code (by omega) hv' hdv' ha hj, hij]
  have h1' : u' = v'.rotate (t % (k - 1)) := by rw [h1, ← hv', List.rotate_mod]
  have ht : t % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
  generalize t % (k - 1) = t at h1' ht
  by_cases h3 : t < k - 3
  · exact ⟨0, by omega, t, h3, key2 0 t (by omega) (by omega) (by simpa using h1')⟩
  · refine ⟨2, by omega, t + 2 - (k - 1), by omega, key2 _ _ (by omega) (by omega) ?_⟩
    rw [h1', List.rotate_rotate, ← List.rotate_mod, hv']
    congr 1
    rw [show t + 2 = (t + 2 - (k - 1)) + (k - 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- A word cannot occur in a chain if its last piece has the cyclic order of an earlier one. -/
theorem not_of_key {k : Nat} (hk : 6 ≤ k) (hk15 : k ≤ 15)
    {w : List (Nat × Nat)} {dl i1 : Nat} (h12 : i1 < w.length) (hd1 : (w.getD i1 (0, 0)).1 ≤ 2) (hd2 : dl ≤ 2)
    (hwit : key k (walk k (w.take i1) (TropicEval.idc k)) = key k (walk k w (TropicEval.idc k)))
    {L : List (List (List Nat))} (hchain : S.IsWChain k L) (hmatch : MatchesWord k w L)
    (hdl : ∀ h : w.length < L.length, k - 1 - dl ≤ (L[w.length]).length) : False := by
  simp only [walk_eq, Native.idc_eq] at hwit
  have hk3 : 3 ≤ k := by omega
  have hL : L ≠ [] := by
    cases L with
    | nil => cases w <;> exact False.elim hmatch
    | cons _ _ => exact List.cons_ne_nil _ _
  have hhead : L.head hL ≠ [] := hchain.pieces_ne _ (List.head_mem hL)
  let e := (L.head hL).head hhead
  have he : S.PermW k e := hchain.words _ (List.head_mem hL) e (List.head_mem hhead)
  let L' := S.relabChain e L
  have hchain' : S.IsWChain k L' := hchain.relabel he
  have hmatch' : MatchesWord k w L' := matchesWord_relabel hk3 hk15 he w L hchain hmatch
  have hlenLL : L'.length = L.length := by simp [L', S.relabChain]
  have hdl' : ∀ h : w.length < L'.length, k - 1 - dl ≤ (L'[w.length]).length := by
    intro h
    have := hdl (by omega)
    simpa [L', S.relabChain] using this
  have hL' : L' ≠ [] := by simp [L', S.relabChain, hL]
  have hhead' : L'.head hL' ≠ [] := hchain'.pieces_ne _ (List.head_mem hL')
  have hcode_id : S.code ((L'.head hL').head hhead') = S.idc k := by
    have h1 : (L'.head hL').head hhead' = e.map (S.relab e) := by
      cases L with
      | nil => exact absurd rfl hL
      | cons P tail =>
        cases P with
        | nil => exact absurd rfl hhead
        | cons x xs => rfl
    rw [h1, S.map_relab_self he.1, he.2.1, ← S.idc_code]
  have hm1 : MatchesWord k (w.take i1) L' :=
    matchesWord_prefix (w.take i1) (w.drop i1) L' (by simpa using hmatch')
  obtain ⟨hw1, h0', hP1, hP0, hc1_hd⟩ := walkWordFast_valid hk3 hk15 (w.take i1) L' hchain' hm1
  obtain ⟨hi2_L, _, hP2, _, hc2_hd⟩ := walkWordFast_valid hk3 hk15 w L' hchain' hmatch'
  have hlen_t1 : (w.take i1).length = i1 := by rw [List.length_take]; omega
  have hi1_L : i1 < L'.length := by omega
  have hP0_code : S.code (L'[0].head hP0) = S.idc k := by
    have h0eq : L'[0] = L'.head hL' := (List.head_eq_getElem_zero hL').symm
    simpa [h0eq] using hcode_id
  have hP1' : L'[i1] ≠ [] := by simpa [hlen_t1] using hP1
  have he1_eq : S.code (L'[i1].head hP1') = walkWordFast k (w.take i1) (S.idc k) := by
    simpa [hlen_t1, hP0_code] using hc1_hd
  have he2_eq : S.code (L'[w.length].head hP2) = walkWordFast k w (S.idc k) := by
    simpa [hP0_code] using hc2_hd
  obtain ⟨_, hlen1⟩ := matchesWord_piece_len w L' i1 hchain' hmatch' h12
  have hlen2 := hdl' hi2_L
  have hcode_piece : ∀ (idx : Nat) (hidx : idx < L'.length) (j : Nat) (hj : j < L'[idx].length)
      (hne : L'[idx] ≠ []), S.code (L'[idx][j]) = pieceAdvance k j (S.code (L'[idx].head hne)) := by
    intro idx hidx j hj hne
    have hperm := hchain'.words L'[idx] (List.getElem_mem hidx)
    have hPle := hchain'.size_le L'[idx] (List.getElem_mem hidx)
    have hcl : List.Pairwise (fun a b => ¬ a ~r b) L'[idx] := by
      have hsp : L' = L'.take idx ++ [L'[idx]] ++ L'.drop (idx + 1) := by
        have := (List.take_append_drop idx L').symm
        rw [List.drop_eq_getElem_cons hidx] at this
        exact this.trans (by simp)
      have hpw := hchain'.classes
      rw [hsp] at hpw
      simp only [List.flatten_append, List.flatten_singleton, List.pairwise_append] at hpw
      exact hpw.1.2.1
    have hdoor := S.door_chain hk3 L'[idx] hperm (hchain'.doors L'[idx] (List.getElem_mem hidx)) hcl
    exact piece_getElem_code (by omega) hk15 hne hperm hdoor hPle hj
  have hp1 : S.PermW k (L'[i1].head hP1') := hchain'.words _ (List.getElem_mem hi1_L) _ (List.head_mem _)
  have hp2 : S.PermW k (L'[w.length].head hP2) := hchain'.words _ (List.getElem_mem hi2_L) _ (List.head_mem _)
  rw [← he1_eq, ← he2_eq] at hwit
  obtain ⟨j1, hj1, j2, hj2, hj⟩ := key_rot hk hp1.2.1 hp2.2.1 (hp1.lt16 hk15) (hp2.lt16 hk15) hwit
  have hj1' : j1 < L'[i1].length := by omega
  have hj2' : j2 < L'[w.length].length := by omega
  rw [← hcode_piece i1 hi1_L j1 hj1' hP1', ← hcode_piece w.length hi2_L j2 hj2' hP2] at hj
  have hq1 : S.PermW k (L'[i1][j1]) := hchain'.words _ (List.getElem_mem hi1_L) _ (List.getElem_mem hj1')
  have hq2 : S.PermW k (L'[w.length][j2]) := hchain'.words _ (List.getElem_mem hi2_L) _ (List.getElem_mem hj2')
  have heq := code_inj _ _ (by rw [hq1.2.1, hq2.2.1]) (hq1.lt16 hk15) (hq2.lt16 hk15) hj
  exact pairwise_flatten_distinct_pieces hchain'.classes h12 hi2_L
    (List.getElem_mem hj1') (List.getElem_mem hj2') (heq ▸ List.IsRotated.refl _)

/-! ### The table of pieces -/

/-- The key of the piece after the first `i` pieces of `w`. -/
def keyAt (k : Nat) (w : List (Nat × Nat)) (i : Nat) : Nat := key k (walk k (w.take i) (TropicEval.idc k))

/-- Every entry of the table is the key of a piece of `w`. -/
def TInv (k : Nat) (w : List (Nat × Nat)) (T : Array Nat) : Prop :=
  ∀ h, T.getD h 0 ≠ 0 → ∃ i < w.length, keyAt k w i = T.getD h 0

theorem find_spec (T : Array Nat) (ky : Nat) : ∀ n h : Nat,
    (find T ky n h = 0 → ∃ h', T.getD h' 0 = ky ∧ T.getD h' 0 ≠ 0) ∧
    (find T ky n h ≠ 0 → T.getD (find T ky n h - 1) 0 = 0)
  | 0, h => by simp [find]
  | n + 1, h => by
    unfold find
    simp only
    by_cases h1 : T.getD h 0 = 0
    · simp only [h1, beq_self_eq_true, ↓reduceIte]
      exact ⟨by omega, fun _ => by simpa using h1⟩
    · have hb : (T.getD h 0 == 0) = false := by simpa using h1
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : T.getD h 0 = ky
      · have hb2 : (T.getD h 0 == ky) = true := by simpa using h2
        simp only [hb2, ↓reduceIte]
        exact ⟨fun _ => ⟨h, h2, h1⟩, fun h3 => absurd rfl h3⟩
      · have hb2 : (T.getD h 0 == ky) = false := by simpa using h2
        simp only [hb2, Bool.false_eq_true, ↓reduceIte]
        exact find_spec T ky n _

theorem getD_set (T : Array Nat) (s v h : Nat) :
    (T.setIfInBounds s v).getD h 0 = if h = s ∧ s < T.size then v else T.getD h 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h1 : s = h
  · subst h1
    by_cases h2 : s < T.size
    · simp [h2]
    · simp [h2]
  · simp [h1, Ne.symm h1]

theorem set_back (T : Array Nat) (s v : Nat) (h : T.getD s 0 = 0) :
    (T.setIfInBounds s v).setIfInBounds s 0 = T := by
  apply Array.ext
  · simp
  · intro i h1 h2
    have h4 : ((T.setIfInBounds s v).setIfInBounds s 0)[i] =
        ((T.setIfInBounds s v).setIfInBounds s 0).getD i 0 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some]
    rw [h4, getD_set, getD_set]
    have h5 : T.getD i 0 = T[i] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
    by_cases h3 : i = s
    · subst h3
      simp [h2, ← h5, h]
    · simp only [h3, false_and, ↓reduceIte]; exact h5

theorem keyAt_append {k : Nat} {w : List (Nat × Nat)} (l : List (Nat × Nat)) {i : Nat} (hi : i ≤ w.length) :
    keyAt k (w ++ l) i = keyAt k w i := by
  unfold keyAt; rw [List.take_append_of_le_length hi]

/-- One more piece. -/
theorem TInv.push {k : Nat} {w : List (Nat × Nat)} {T : Array Nat} (hT : TInv k w T) (s : Nat) (y : Nat × Nat) :
    TInv k (w ++ [y]) (T.setIfInBounds s (keyAt k w w.length)) := by
  intro h hne
  rw [getD_set] at hne ⊢
  split_ifs at hne ⊢ with h1
  · exact ⟨w.length, by simp, keyAt_append _ (le_refl _)⟩
  · obtain ⟨i, hi, he⟩ := hT h hne
    exact ⟨i, by simp; omega, by rw [keyAt_append _ (by omega)]; exact he⟩

theorem TInv.skip {k : Nat} {w : List (Nat × Nat)} {T : Array Nat} (hT : TInv k w T) (y : Nat × Nat) :
    TInv k (w ++ [y]) T := by
  intro h hne
  obtain ⟨i, hi, he⟩ := hT h hne
  exact ⟨i, by simp; omega, by rw [keyAt_append _ (by omega)]; exact he⟩

theorem walk_succ (k : Nat) (w : List (Nat × Nat)) (d t x : Nat) :
    walk k (w ++ [(d, t)]) x = GapEval.stepPiece k d t (walk k w x) := by
  rw [walk_append]; rfl

theorem keyAt_len (k : Nat) (w : List (Nat × Nat)) : keyAt k w w.length = key k (walk k w (TropicEval.idc k)) := by
  unfold keyAt; rw [List.take_length]

end SuperpermLowerBounds.Tropic.Lazy
