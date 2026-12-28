import LowerBounds.TropicNative
import GapEval

/-!
# Soundness of gap certificates

`GapEval.check p T D = true` implies the lower bound of Theorem C with slope `p.cn / p.q` and
constant `p.bn / p.q`. The reading of a chain as a list of seams, the window flag and the collision
test are those of Stefan Djokovic's `TropicSound.lean`; the certificate format is new.
-/

namespace SuperpermLowerBounds.Tropic.Gap

open Hunter PreimageChain SuperpermutationBounds S ChainC
open GapEval

/-! ### Collisions, with the piece after the word -/

theorem gpw_eq (n : Nat) : GapEval.pw n = S.pw n := by
  rw [← Native.pw_eq]
  unfold GapEval.pw
  split
  · rename_i h; interval_cases n <;> simp [pwT]
  · rfl

theorem grotl_eq (k c i : Nat) : GapEval.rotl k c i = S.rotl k c i := by
  unfold GapEval.rotl; simp only [gpw_eq]; rfl

theorem gpieceAdvance_eq (k r c : Nat) : GapEval.pieceAdvance k r c = pieceAdvance k r c := by
  unfold GapEval.pieceAdvance pieceAdvance; rw [grotl_eq]

theorem gw3Code_eq (k y t : Nat) : GapEval.w3Code k y t = w3Code k y t := by
  unfold GapEval.w3Code w3Code; simp only [gpw_eq]
  rcases t with _ | _ | _ | _ | t <;> rfl

theorem gstepPiece_eq (k d t cur : Nat) : GapEval.stepPiece k d t cur = stepPiece k d t cur := by
  unfold GapEval.stepPiece stepPiece S.exc
  simp only [gw3Code_eq, gpieceAdvance_eq, gpw_eq]; rfl

theorem isRotated_of_gcanon {k : Nat} {u v : List Nat} (hu : u.length = k) (hv : v.length = k)
    (hdu : ∀ a ∈ u, a < 16) (hdv : ∀ a ∈ v, a < 16)
    (h : GapEval.canon k (S.code u) = GapEval.canon k (S.code v)) : u ~r v := by
  unfold GapEval.canon at h
  rw [grotl_eq, grotl_eq, rotl_code k u hu hdu _ (by omega), rotl_code k v hv hdv _ (by omega)] at h
  have he := code_inj _ _ (by rw [List.length_rotate, List.length_rotate, hu, hv])
    (fun a ha => hdu a (List.mem_rotate.mp ha)) (fun a ha => hdv a (List.mem_rotate.mp ha)) h
  have h1 : u ~r u.rotate (k - 1 - place k k (S.code u)) := ⟨_, rfl⟩
  have h2 : v ~r v.rotate (k - 1 - place k k (S.code v)) := ⟨_, rfl⟩
  rw [he] at h1
  exact h1.trans h2.symm

theorem walk_eq (k : Nat) (w : List (Nat × Nat)) (cur : Nat) :
    GapEval.walk k w cur = walkWordFast k w cur := by
  induction w generalizing cur with
  | nil => rfl
  | cons a r ih =>
    rcases a with ⟨d, t⟩
    rw [GapEval.walk, ih, gstepPiece_eq]; rfl

theorem not_of_clash {k : Nat} (hk : 3 ≤ k) (hk15 : k ≤ 15)
    {w : List (Nat × Nat)} {dl i1 j1 i2 j2 : Nat} (hwit : clash k w dl i1 j1 i2 j2 = true)
    {L : List (List (List Nat))} (hchain : S.IsWChain k L) (hmatch : MatchesWord k w L)
    (hdl : ∀ h : w.length < L.length, k - 1 - dl ≤ (L[w.length]).length) : False := by
  unfold clash at hwit
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, gpieceAdvance_eq,
    walk_eq, Native.idc_eq] at hwit
  obtain ⟨⟨⟨⟨h12, hi2⟩, hj1⟩, hj2⟩, hwit⟩ := hwit
  have hL : L ≠ [] := by
    cases L with
    | nil => cases w <;> exact False.elim hmatch
    | cons _ _ => exact List.cons_ne_nil _ _
  have hhead : L.head hL ≠ [] := hchain.pieces_ne _ (List.head_mem hL)
  let e := (L.head hL).head hhead
  have he : S.PermW k e := hchain.words _ (List.head_mem hL) e (List.head_mem hhead)
  let L' := S.relabChain e L
  have hchain' : S.IsWChain k L' := hchain.relabel he
  have hmatch' : MatchesWord k w L' := matchesWord_relabel hk hk15 he w L hchain hmatch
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
  have hm2 : MatchesWord k (w.take i2) L' :=
    matchesWord_prefix (w.take i2) (w.drop i2) L' (by simpa using hmatch')
  obtain ⟨hw1, h0', hP1, hP0, hc1_hd⟩ := walkWordFast_valid hk hk15 (w.take i1) L' hchain' hm1
  obtain ⟨hw2, _, hP2, _, hc2_hd⟩ := walkWordFast_valid hk hk15 (w.take i2) L' hchain' hm2
  have hlen_t1 : (w.take i1).length = i1 := by rw [List.length_take]; omega
  have hlen_t2 : (w.take i2).length = i2 := by rw [List.length_take]; omega
  have hi1_L : i1 < L'.length := by omega
  have hi2_L : i2 < L'.length := by omega
  have htake_eq : w.take i2 = w.take i1 ++ (w.drop i1).take (i2 - i1) := by
    have := List.take_append_drop i1 (w.take i2)
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at this
    exact this.symm
  have hP0_code : S.code (L'[0].head hP0) = S.idc k := by
    have h0eq : L'[0] = L'.head hL' := (List.head_eq_getElem_zero hL').symm
    simpa [h0eq] using hcode_id
  have he1_eq : S.code (L'[i1].head (by simpa [hlen_t1] using hP1)) = walkWordFast k (w.take i1) (S.idc k) := by
    simpa [hlen_t1, hP0_code] using hc1_hd
  have he2_eq : S.code (L'[i2].head (by simpa [hlen_t2] using hP2)) =
      walkWordFast k ((w.drop i1).take (i2 - i1)) (walkWordFast k (w.take i1) (S.idc k)) := by
    rw [← walkWordFast_append, ← htake_eq]
    simpa [hlen_t2, hP0_code] using hc2_hd
  obtain ⟨_, hlen1⟩ := matchesWord_piece_len w L' i1 hchain' hmatch' (by omega)
  have hj1_lt : j1 < L'[i1].length := by omega
  have hj2_lt : j2 < L'[i2].length := by
    by_cases hi2w : i2 < w.length
    · simp only [hi2w, ↓reduceIte] at hj2
      obtain ⟨_, hlen2⟩ := matchesWord_piece_len w L' i2 hchain' hmatch' hi2w
      omega
    · have hEq : i2 = w.length := by omega
      subst hEq
      simp only [lt_irrefl, ↓reduceIte] at hj2
      have := hdl' hi2_L
      omega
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
    have hdoor := S.door_chain hk L'[idx] hperm (hchain'.doors L'[idx] (List.getElem_mem hidx)) hcl
    exact piece_getElem_code (by omega) hk15 hne hperm hdoor hPle hj
  have hc1_eq : S.code (L'[i1][j1]) = pieceAdvance k j1 (walkWordFast k (w.take i1) (S.idc k)) := by
    rw [hcode_piece i1 hi1_L j1 hj1_lt (by simpa [hlen_t1] using hP1), he1_eq]
  have hc2_eq : S.code (L'[i2][j2]) =
      pieceAdvance k j2 (walkWordFast k ((w.drop i1).take (i2 - i1)) (walkWordFast k (w.take i1) (S.idc k))) := by
    rw [hcode_piece i2 hi2_L j2 hj2_lt (by simpa [hlen_t2] using hP2), he2_eq]
  rw [← hc1_eq, ← hc2_eq] at hwit
  have hp1 : S.PermW k (L'[i1][j1]) := hchain'.words _ (List.getElem_mem hi1_L) _ (List.getElem_mem hj1_lt)
  have hp2 : S.PermW k (L'[i2][j2]) := hchain'.words _ (List.getElem_mem hi2_L) _ (List.getElem_mem hj2_lt)
  have hrot : L'[i1][j1] ~r L'[i2][j2] :=
    isRotated_of_gcanon hp1.2.1 hp2.2.1 (hp1.lt16 hk15) (hp2.lt16 hk15) hwit
  exact pairwise_flatten_distinct_pieces hchain'.classes h12 hi2_L
    (List.getElem_mem hj1_lt) (List.getElem_mem hj2_lt) hrot

/-- A word whose last piece has deficit at most `dl` cannot occur if it collides. -/
theorem infix_clash {k : Nat} (hk : 3 ≤ k) (hk15 : k ≤ 15) {L : List (List (List Nat))}
    (hchain : S.IsWChain k L) {ts : List (Nat × Nat)} (hmatch : MatchesWord k ts L)
    {w : List (Nat × Nat)} {dl t i1 j1 i2 j2 : Nat} (hwit : clash k w dl i1 j1 i2 j2 = true)
    (hinf : w ++ [(dl, t)] <:+: ts) : False := by
  obtain ⟨pre, post, rfl⟩ := hinf
  have h1 : MatchesWord k ((w ++ [(dl, t)]) ++ post) (L.drop pre.length) := by
    rw [List.append_assoc] at hmatch
    exact matchesWord_drop pre _ L hmatch
  have h2 : MatchesWord k (w ++ [(dl, t)]) (L.drop pre.length) := matchesWord_prefix _ post _ h1
  have h3 : MatchesWord k w (L.drop pre.length) := matchesWord_prefix _ _ _ h2
  have hc := hchain.infix (drop_infix pre.length L)
  refine not_of_clash hk hk15 hwit hc h3 fun h => ?_
  obtain ⟨_, hl⟩ := matchesWord_piece_len (w ++ [(dl, t)]) _ w.length hc h2 (by simp)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some] at hl
  omega

/-- The same at the end of the chain. -/
theorem suffix_clash {k : Nat} (hk : 3 ≤ k) (hk15 : k ≤ 15) {L : List (List (List Nat))}
    (hchain : S.IsWChain k L) {ts : List (Nat × Nat)} (hmatch : MatchesWord k ts L)
    {dl : Nat} (hlast : ∀ h : ts.length < L.length, k - 1 - dl ≤ (L[ts.length]).length)
    {w : List (Nat × Nat)} {i1 j1 i2 j2 : Nat} (hwit : clash k w dl i1 j1 i2 j2 = true)
    (hsuf : w <:+ ts) : False := by
  obtain ⟨pre, rfl⟩ := hsuf
  have h1 : MatchesWord k w (L.drop pre.length) := matchesWord_drop pre _ L hmatch
  refine not_of_clash hk hk15 hwit (hchain.infix (drop_infix pre.length L)) h1 fun h => ?_
  have hl : (pre ++ w).length < L.length := by
    rw [List.length_drop] at h; rw [List.length_append]; omega
  have := hlast hl
  simpa [List.length_append] using this


/-! ### The tests on pairs of letters -/

theorem anyBelow_spec {f : Nat → Bool} : ∀ {n : Nat}, anyBelow f n = true → ∃ i < n, f i = true
  | 0, h => by simp [anyBelow] at h
  | n + 1, h => by
    simp only [anyBelow, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨n, by omega, h⟩
    · obtain ⟨i, hi, hf⟩ := anyBelow_spec h
      exact ⟨i, by omega, hf⟩

theorem allBelow_spec {f : Nat → Bool} : ∀ {n : Nat}, GapEval.allBelow f n = true → ∀ i < n, f i = true
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    simp only [GapEval.allBelow, Bool.and_eq_true] at h
    by_cases he : i = n
    · subst he; exact h.1
    · exact allBelow_spec h.2 i (by omega)

theorem sym_eq (m d t : Nat) : GapEval.sym m d t = expandSym m d t := rfl

/-- `nxF` is `nextF`. -/
theorem nextF_eq (f m d : Nat) : nextF f m d = if nxF f m d = 3 then none else some (nxF f m d) := by
  unfold nextF nxF
  have hb : Nat.ble 1 m = decide (m ≥ 1) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq]
  rw [hb]
  by_cases h1 : (f == 1 && (decide (m ≥ 1) || d == 0)) = true
  · simp [h1]
  · simp only [h1]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · by_cases hd1 : d = 1
      · subst hd1
        by_cases hm : m ≥ 1
        · simp [hm]
        · by_cases hf : f = 2 <;> simp [hm, hf]
      · simp [hd0, hd1]

theorem bad_spec {k : Nat} {a : Nat × Nat × Nat} {m d : Nat} (hb : bad k a m d = true) :
    ∃ i1 j1 j2, clash k (expandSym a.1 a.2.1 a.2.2 ++ List.replicate m (0, 4)) d i1 j1
      (expandSym a.1 a.2.1 a.2.2 ++ List.replicate m (0, 4)).length j2 = true := by
  unfold bad at hb
  obtain ⟨i1, _, hb⟩ := anyBelow_spec hb
  obtain ⟨j1, _, hb⟩ := anyBelow_spec hb
  obtain ⟨j2, _, hb⟩ := anyBelow_spec (Bool.and_eq_true_iff.mp hb).2
  exact ⟨i1, j1, j2, hb⟩

theorem badS_spec {k : Nat} {a : Nat × Nat × Nat} {m d t : Nat} (hb : badS k a m d t = true) :
    ∃ i1 j1, clash k (expandSym a.1 a.2.1 a.2.2 ++ expandSym m d t) (k - 2) i1 j1
      (expandSym a.1 a.2.1 a.2.2 ++ expandSym m d t).length 0 = true := by
  unfold badS at hb
  obtain ⟨i1, _, hb⟩ := anyBelow_spec hb
  obtain ⟨j1, _, hb⟩ := anyBelow_spec hb
  exact ⟨i1, j1, (Bool.and_eq_true_iff.mp hb).2⟩

section Chain

variable {k : Nat} (hk : 3 ≤ k) (hk15 : k ≤ 15) {L : List (List (List Nat))}
  (hchain : S.IsWChain k L) {ts : List (Nat × Nat)} (hmatch : MatchesWord k ts L)

include hk hk15 hchain hmatch

/-- A collision of the letter `a` with what follows it, all of it inside the chain. -/
theorem bad_infix {a : Nat × Nat × Nat} {m d t : Nat} (hb : bad k a m d = true)
    (hinf : expandSym a.1 a.2.1 a.2.2 ++ List.replicate m (0, 4) ++ [(d, t)] <:+: ts) : False := by
  obtain ⟨i1, j1, j2, hb⟩ := bad_spec hb
  exact infix_clash hk hk15 hchain hmatch hb hinf

theorem bad'_infix {a : Nat × Nat × Nat} {m d t : Nat} (hb : bad' k a m d = true)
    (hinf : expandSym a.1 a.2.1 a.2.2 ++ List.replicate m (0, 4) ++ [(d, t)] <:+: ts) : False := by
  unfold bad' at hb
  rcases Bool.or_eq_true_iff.mp hb with hb | hb
  · exact bad_infix hk hk15 hchain hmatch hb hinf
  · obtain ⟨m', hm', hb⟩ := anyBelow_spec hb
    refine bad_infix hk hk15 hchain hmatch (t := 4) hb (List.IsInfix.trans ?_ hinf)
    refine ⟨[], List.replicate (m - m' - 1) (0, 4) ++ [(d, t)], ?_⟩
    have : List.replicate m ((0 : Nat), (4 : Nat)) =
        List.replicate m' (0, 4) ++ [(0, 4)] ++ List.replicate (m - m' - 1) (0, 4) := by
      rw [← List.replicate_succ', ← List.replicate_add]
      congr 1; omega
    rw [this]; simp [List.append_assoc]

theorem bad'_suffix {a : Nat × Nat × Nat} {m d : Nat} (hb : bad' k a m d = true)
    (hlast : ∀ h : ts.length < L.length, k - 1 - d ≤ (L[ts.length]).length)
    (hsuf : expandSym a.1 a.2.1 a.2.2 ++ List.replicate m (0, 4) <:+ ts) : False := by
  unfold bad' at hb
  rcases Bool.or_eq_true_iff.mp hb with hb | hb
  · obtain ⟨i1, j1, j2, hb⟩ := bad_spec hb
    exact suffix_clash hk hk15 hchain hmatch hlast hb hsuf
  · obtain ⟨m', hm', hb⟩ := anyBelow_spec hb
    refine bad_infix hk hk15 hchain hmatch (t := 4) hb (List.IsInfix.trans ?_ hsuf.isInfix)
    refine ⟨[], List.replicate (m - m' - 1) (0, 4), ?_⟩
    have : List.replicate m ((0 : Nat), (4 : Nat)) =
        List.replicate m' (0, 4) ++ [(0, 4)] ++ List.replicate (m - m' - 1) (0, 4) := by
      rw [← List.replicate_succ', ← List.replicate_add]
      congr 1; omega
    rw [this]; simp [List.append_assoc]

/-- A collision of the letter `a` with the first block after the next letter. -/
theorem badS_infix {a : Nat × Nat × Nat} {m d t : Nat} (hb : badS k a m d t = true)
    (hinf : expandSym a.1 a.2.1 a.2.2 ++ expandSym m d t <:+: ts) : False := by
  obtain ⟨i1, j1, hb⟩ := badS_spec hb
  obtain ⟨pre, post, rfl⟩ := hinf
  have h1 : MatchesWord k ((expandSym a.1 a.2.1 a.2.2 ++ expandSym m d t) ++ post) (L.drop pre.length) := by
    rw [List.append_assoc] at hmatch
    exact matchesWord_drop pre _ L hmatch
  have hc := hchain.infix (drop_infix pre.length L)
  refine not_of_clash hk hk15 hb hc (matchesWord_prefix _ post _ h1) fun h => ?_
  have := List.length_pos_of_ne_nil (hc.pieces_ne _ (List.getElem_mem h))
  omega

end Chain

/-! ### Gap words -/

theorem stream_length (k n : Nat) : (stream k n).length = n := by simp [stream]

theorem stream_succ (k n : Nat) :
    stream k (n + 1) = stream k n ++ [(if n % (k - 3) = 0 then 2 else 0, 4)] := by
  unfold stream
  rw [List.range_succ, List.map_append]
  by_cases h : n % (k - 3) = 0 <;> simp [h]

theorem stream_add_mul (k a n : Nat) :
    stream k ((k - 3) * a + n) = stream k ((k - 3) * a) ++ stream k n := by
  induction n with
  | zero => simp [stream]
  | succ n ih =>
    rw [← Nat.add_assoc, stream_succ, ih, stream_succ, List.append_assoc]
    rw [Nat.mul_add_mod]

theorem stream_prefix (k : Nat) {a b : Nat} (h : a ≤ b) : stream k a <+: stream k b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact List.prefix_refl _
  | succ b ih =>
    by_cases he : a = b + 1
    · subst he; exact List.prefix_refl _
    · rw [stream_succ]
      exact (ih (by omega)).trans (List.prefix_append _ _)

/-- `r` full pieces after the first piece of a section stay in the section. -/
theorem stream_full (k z : Nat) : ∀ r : Nat, r ≤ k - 4 → 4 ≤ k →
    stream k ((k - 3) * z + 1) ++ List.replicate r (0, 4) = stream k ((k - 3) * z + 1 + r)
  | 0, _, _ => by simp
  | r + 1, hr, hk => by
    rw [List.replicate_succ', ← List.append_assoc, stream_full k z r (by omega) hk, ← Nat.add_assoc,
      stream_succ]
    have h1 : ((k - 3) * z + 1 + r) % (k - 3) ≠ 0 := by
      rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    simp [h1]

theorem stream_door (k z : Nat) : stream k ((k - 3) * z) ++ [(2, 4)] = stream k ((k - 3) * z + 1) := by
  rw [stream_succ]; simp

theorem rawW_append (k : Nat) (a b : List Nat) : rawW k (a ++ b) = rawW k a ++ rawW k b := by
  simp [rawW]

theorem rawW_single (k g : Nat) : rawW k [g] = stream k ((k - 3) * g + (k - 4)) := by
  simp [rawW]

/-- `a` is empty, or it is an end of `b` whose first gap may be cut. -/
def Suf (a b : List Nat) : Prop :=
  a = [] ∨ ∃ pre g g' r, b = pre ++ g :: r ∧ a = g' :: r ∧ g' ≤ g

theorem Suf.refl (a : List Nat) : Suf a a := by
  cases a with
  | nil => exact Or.inl rfl
  | cons g r => exact Or.inr ⟨[], g, g, r, rfl, rfl, le_refl _⟩

theorem Suf.trans {a b c : List Nat} (h1 : Suf a b) (h2 : Suf b c) : Suf a c := by
  rcases h1 with rfl | ⟨pre, g, g', r, rfl, rfl, hg⟩
  · exact Or.inl rfl
  · rcases h2 with h | ⟨pre2, x, x', r2, rfl, h, hx⟩
    · simp at h
    · cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr ⟨pre2, x, g', r, rfl, rfl, by omega⟩
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inr ⟨pre2 ++ x :: ys, g, g', r, by simp, rfl, hg⟩

theorem Suf.append {a b : List Nat} (h : Suf a b) (g : Nat) : Suf (a ++ [g]) (b ++ [g]) := by
  rcases h with rfl | ⟨pre, x, x', r, rfl, rfl, hx⟩
  · exact Or.inr ⟨b, g, g, [], rfl, rfl, le_refl _⟩
  · exact Or.inr ⟨pre, x, x', r ++ [g], by simp, by simp, hx⟩

/-- Size of a gap word. -/
def mu (gs : List Nat) : Nat := gs.sum + gs.length

theorem Suf.mu_le {a b : List Nat} (h : Suf a b) : mu a ≤ mu b := by
  rcases h with rfl | ⟨pre, x, x', r, rfl, rfl, hx⟩
  · simp [mu]
  · simp [mu]; omega

theorem mu_append (a : List Nat) (g : Nat) : mu (a ++ [g]) = mu a + g + 1 := by
  simp [mu]; omega

theorem Suf.raw {k : Nat} {a b : List Nat} (h : Suf a b) : rawW k a <:+ rawW k b := by
  rcases h with rfl | ⟨pre, x, x', r, rfl, rfl, hx⟩
  · exact List.nil_suffix
  · refine ⟨rawW k pre ++ stream k ((k - 3) * (x - x')), ?_⟩
    have h1 : (k - 3) * x + (k - 4) = (k - 3) * (x - x') + ((k - 3) * x' + (k - 4)) := by
      rw [← Nat.add_assoc, ← Nat.mul_add]
      congr 2; omega
    have h2 : stream k ((k - 3) * x + (k - 4)) =
        stream k ((k - 3) * (x - x')) ++ stream k ((k - 3) * x' + (k - 4)) := by
      rw [h1, stream_add_mul]
    rw [rawW_append]
    simp only [rawW, List.flatMap_cons]
    rw [h2]
    simp only [List.append_assoc]

/-- The node `v` stands for the gap word `gs`. -/
inductive Rep (D : Data) : Nat → List Nat → Prop where
  | root : Rep D 0 []
  | step {u v : Nat} {gs : List Nat} : Rep D u gs → v ≠ 0 → v < D.N → D.parA v = u →
      Rep D v (gs ++ [D.gapA v])

theorem Rep.nil_of_zero {D : Data} {gs : List Nat} (h : Rep D 0 gs) : gs = [] := by
  cases h with
  | root => rfl
  | step _ h0 _ _ => exact absurd rfl h0

theorem Rep.lt {D : Data} (h0 : 0 < D.N) {u : Nat} {gs : List Nat} (h : Rep D u gs) : u < D.N := by
  cases h with
  | root => exact h0
  | step _ _ h _ => exact h

theorem walk_append (k : Nat) (a b : List (Nat × Nat)) (cur : Nat) :
    GapEval.walk k (a ++ b) cur = GapEval.walk k b (GapEval.walk k a cur) := by
  rw [walk_eq, walk_eq, walk_eq, walkWordFast_append]

theorem code_eq {k : Nat} {D : Data} (h0 : D.codeA 0 = TropicEval.idc k)
    (hc : ∀ v < D.N, v ≠ 0 → D.codeA v =
      GapEval.walk k (stream k ((k - 3) * D.gapA v + (k - 4))) (D.codeA (D.parA v))) :
    ∀ {u : Nat} {gs : List Nat}, Rep D u gs → D.codeA u = GapEval.walk k (rawW k gs) (TropicEval.idc k) := by
  intro u gs h
  induction h with
  | root => rw [h0]; rfl
  | step _ hv0 hvN hp ih => rw [hc _ hvN hv0, hp, ih, rawW_append, rawW_single, walk_append]

theorem word_eq {D : Data} (hpar : ∀ v < D.N, v ≠ 0 → D.parA v < v) :
    ∀ {u : Nat} {gs : List Nat}, Rep D u gs → ∀ (n : Nat) (acc : List Nat), u ≤ n →
      D.word n u acc = gs ++ acc := by
  intro u gs h
  induction h with
  | root => intro n acc _; cases n <;> simp [Data.word]
  | @step u v gs hu hv0 hvN hp ih =>
    intro n acc hn
    have hlt := hpar v hvN hv0
    cases n with
    | zero => omega
    | succ n =>
      have hb : (v == 0) = false := by simpa using hv0
      simp only [Data.word, hb, Bool.false_eq_true, ↓reduceIte]
      rw [hp, ih n _ (by omega)]
      simp

/-- Every word starts like a section. -/
theorem raw_prefix (k : Nat) {gs : List Nat} (n : Nat) {i : Nat}
    (hi' : i ≤ k - 4 ∨ (0 < gs.headD 1 ∧ i ≤ k - 3)) (hg : gs = [] → i ≤ n) :
    stream k i <+: rawW k gs ++ stream k n := by
  cases gs with
  | nil => simpa [rawW] using stream_prefix k (hg rfl)
  | cons g r =>
    have h0 : i ≤ (k - 3) * g + (k - 4) := by
      rcases hi' with h | ⟨h, h'⟩
      · omega
      · simp only [List.headD_cons] at h
        have := Nat.mul_le_mul_left (k - 3) h
        omega
    refine (stream_prefix k h0).trans ?_
    simp only [rawW, List.flatMap_cons, List.append_assoc]
    exact List.prefix_append _ _

theorem raw_length (k : Nat) (gs : List Nat) : (if gs = [] then 0 else k - 4) ≤ (rawW k gs).length := by
  cases gs with
  | nil => simp
  | cons g r => simp only [rawW, List.flatMap_cons, List.length_append, stream_length]; simp; omega

theorem stream_def_le (k n : Nat) : ∀ x ∈ stream k n, x.1 ≤ 2 := by
  intro x hx
  unfold stream at hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  split <;> simp

theorem raw_def_le (k : Nat) (gs : List Nat) (n i : Nat) :
    ((rawW k gs ++ stream k n).getD i (0, 0)).1 ≤ 2 := by
  by_cases hi : i < (rawW k gs ++ stream k n).length
  · rw [List.getD_eq_getElem _ _ hi]
    rcases List.mem_append.mp (List.getElem_mem hi) with h | h
    · obtain ⟨g, _, h⟩ := List.mem_flatMap.mp h
      exact stream_def_le _ _ _ h
    · exact stream_def_le _ _ _ h
  · rw [List.getD_eq_default _ _ (by omega)]; simp

theorem kid_spec {D : Data} {u g : Nat} (h : D.kid u g ≠ 0) :
    D.kid u g < D.N ∧ D.parA (D.kid u g) = u ∧ D.gapA (D.kid u g) = g := by
  unfold Data.kid at h ⊢
  simp only at h ⊢
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Nat.blt_eq] at hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Nat.blt_eq, hc, not_false_eq_true,
      and_self, ↓reduceIte]
  · exact absurd rfl h

theorem rep_kid {D : Data} {u g : Nat} {gs : List Nat} (hu : Rep D u gs) (h : D.kid u g ≠ 0) :
    Rep D (D.kid u g) (gs ++ [g]) := by
  obtain ⟨h1, h2, h3⟩ := kid_spec h
  have := Rep.step hu h h1 h2
  rwa [h3] at this

theorem rootKid_spec {D : Data} : ∀ g : Nat,
    ∃ gs', Rep D (D.rootKid g) gs' ∧ (gs' = [] ∨ ∃ g' ≤ g, gs' = [g'])
  | 0 => by
    unfold Data.rootKid
    by_cases h : D.kid 0 0 = 0
    · rw [h]; exact ⟨[], .root, Or.inl rfl⟩
    · exact ⟨[0], rep_kid .root h, Or.inr ⟨0, le_refl _, rfl⟩⟩
  | g + 1 => by
    unfold Data.rootKid
    by_cases h : D.kid 0 (g + 1) = 0
    · obtain ⟨gs', h1, h2⟩ := rootKid_spec (D := D) g
      refine ⟨gs', by simpa [h] using h1, ?_⟩
      rcases h2 with h2 | ⟨g', hg', h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨g', by omega, h2⟩
    · exact ⟨[g + 1], by simpa [h] using rep_kid (g := g + 1) .root h, Or.inr ⟨g + 1, le_refl _, rfl⟩⟩

/-- The failure link of `v` stands for a shorter end of its word. -/
def FailOk (D : Data) (v : Nat) (gs : List Nat) : Prop :=
  ∃ gs', Rep D (D.failA v) gs' ∧ Suf gs' gs ∧ mu gs' < mu gs

theorem go_spec {D : Data} (g : Nat) : ∀ (n u : Nat) (gs : List Nat), Rep D u gs →
    (∀ v gsv, Rep D v gsv → mu gsv ≤ mu gs → v ≠ 0 → FailOk D v gsv) →
    ∃ gs', Rep D (D.go g n u) gs' ∧ Suf gs' (gs ++ [g])
  | 0, u, gs, _, _ => ⟨[], .root, Or.inl rfl⟩
  | n + 1, u, gs, hu, hf => by
    unfold Data.go
    by_cases h0 : u = 0
    · subst h0
      obtain rfl := hu.nil_of_zero
      obtain ⟨gs', h1, h2⟩ := rootKid_spec (D := D) g
      refine ⟨gs', by simpa using h1, ?_⟩
      rcases h2 with rfl | ⟨g', hg', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨[], g, g', [], rfl, rfl, hg'⟩
    · have hb : (u == 0) = false := by simpa using h0
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hk : D.kid u g = 0
      · obtain ⟨gs1, h1, h2, h3⟩ := hf u gs hu (le_refl _) h0
        obtain ⟨gs', h4, h5⟩ := go_spec g n (D.failA u) gs1 h1
          (fun v gsv hv hm hv0 => hf v gsv hv (by omega) hv0)
        exact ⟨gs', by simpa [hk] using h4, h5.trans (h2.append g)⟩
      · exact ⟨gs ++ [g], by simpa [hk] using rep_kid hu hk, Suf.refl _⟩

theorem failOk_all {D : Data} (hfail : ∀ v < D.N, v ≠ 0 → D.failA v = D.goF v) :
    ∀ (M v : Nat) (gs : List Nat), Rep D v gs → mu gs ≤ M → v ≠ 0 → FailOk D v gs := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro v gs hv hM hv0
    cases hv with
    | root => exact absurd rfl hv0
    | @step u _ gs hu _ hvN hp =>
      rw [mu_append] at hM
      have hfv := hfail v hvN hv0
      unfold FailOk
      rw [hfv]
      unfold Data.goF
      by_cases hu0 : u = 0
      · subst hu0
        obtain rfl := hu.nil_of_zero
        have hb : (D.parA v == 0) = true := by simp [hp]
        simp only [hb, ↓reduceIte]
        cases hg : D.gapA v with
        | zero => exact ⟨[], .root, Or.inl rfl, by simp [mu]⟩
        | succ g =>
          obtain ⟨gs', h1, h2⟩ := rootKid_spec (D := D) g
          refine ⟨gs', h1, ?_⟩
          rcases h2 with rfl | ⟨g', hg', rfl⟩
          · exact ⟨Or.inl rfl, by simp [mu]⟩
          · exact ⟨Or.inr ⟨[], g + 1, g', [], rfl, rfl, by omega⟩, by simp [mu]; omega⟩
      · have hb : (D.parA v == 0) = false := by simpa [hp] using hu0
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨gs1, h1, h2, h3⟩ := ih (mu gs) (by omega) u gs hu (le_refl _) hu0
        obtain ⟨gs', h4, h5⟩ := go_spec (D := D) (D.gapA v) fuel (D.failA u) gs1 h1
          (fun x gsx hx hm hx0 => ih (mu gsx) (by omega) x gsx hx (le_refl _) hx0)
        refine ⟨gs', by rw [hp]; exact h4, h5.trans (h2.append _), ?_⟩
        have := h5.mu_le
        rw [mu_append] at this ⊢
        omega

/-! ### What a successful check says -/

structure NodeFacts (p : P) (D : Data) : Prop where
  pos : 0 < D.N
  code0 : D.codeA 0 = TropicEval.idc p.k
  own0 : D.ownOk p 0 = true
  V0 : D.VA 0 = 2 * p.cn
  par_lt : ∀ v < D.N, v ≠ 0 → D.parA v < v
  fail_eq : ∀ v < D.N, v ≠ 0 → D.failA v = D.goF v
  code_ok : ∀ v < D.N, v ≠ 0 → D.codeA v =
    GapEval.walk p.k (stream p.k ((p.k - 3) * D.gapA v + (p.k - 4))) (D.codeA (D.parA v))
  lim_ok : ∀ v < D.N, v ≠ 0 → D.limA (D.failA v) ≤ D.limA v ∨ D.ownOk p v = true
  cap : ∀ v < D.N, D.VA v + 2 * p.cn * (D.limA v / (p.k - 3)) ≤ p.bn
  edge : ∀ v < D.N, ∀ g, (p.k - 3) * g + (p.k - 3 - 1) ≤ D.limA v → g < D.limA v / (p.k - 3) + 1 →
    D.go g fuel v < D.N → D.VA v + 2 * p.cn * (g + 1) ≤ D.VA (D.go g fuel v) + 2 * p.q

theorem allRange_spec {f : Nat → Bool} {n : Nat} (h : allRange f n = true) : ∀ i < n, f i = true := by
  intro i hi
  unfold allRange at h
  have h1 := allBelow_spec h (i / 4096) (by have := Nat.div_le_div_right (c := 4096) hi.le; omega)
  have h2 := allBelow_spec h1 (i % 4096) (Nat.mod_lt _ (by omega))
  have h3 : i / 4096 * 4096 + i % 4096 = i := by omega
  rw [h3] at h2
  rcases Bool.or_eq_true_iff.mp h2 with h4 | h4
  · have := Nat.le_of_ble_eq_true h4; omega
  · exact h4

theorem nodeFacts {p : P} {D : Data} (h0 : D.rootOk p = true) (h : allRange (D.nodeOk p) D.N = true) :
    NodeFacts p D := by
  unfold Data.rootOk at h0
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h0
  have hn := allRange_spec h
  have key : ∀ v < D.N,
      (v ≠ 0 → D.parA v < v ∧ D.failA v = D.goF v ∧
        D.codeA v = GapEval.walk p.k (stream p.k ((p.k - 3) * D.gapA v + (p.k - 4))) (D.codeA (D.parA v)) ∧
        (D.limA (D.failA v) ≤ D.limA v ∨ D.ownOk p v = true)) ∧
      D.VA v + 2 * p.cn * (D.limA v / (p.k - 3)) ≤ p.bn ∧
      2 * p.cn ≤ D.VA v ∧
      ∀ g, (p.k - 3) * g + (p.k - 3 - 1) ≤ D.limA v → g < D.limA v / (p.k - 3) + 1 →
        D.VA v + 2 * p.cn * (g + 1) ≤ 2 * p.cn + 2 * p.q ∨
          D.VA v + 2 * p.cn * (g + 1) ≤ D.VA (D.go g fuel v) + 2 * p.q := by
    intro v hv
    have := hn v hv
    unfold Data.nodeOk at this
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] at this
    obtain ⟨⟨⟨h1, h2⟩, h2'⟩, h3⟩ := this
    refine ⟨fun hv0 => ?_, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h2', fun g hg1 hg2 => ?_⟩
    · rcases h1 with h1 | ⟨⟨⟨h4, h5⟩, h7⟩, h6⟩
      · exact absurd h1 hv0
      · refine ⟨h4, h5, h7, ?_⟩
        rcases h6 with (h6 | h6) | h6
        · exact Or.inl (Nat.eq_of_beq_eq_true h6).le
        · exact Or.inl h6.le
        · exact Or.inr h6
    · have h4 := allBelow_spec h3 g hg2
      simp only [Bool.or_eq_true, Nat.blt_eq] at h4
      rcases h4 with (h4 | h4) | h4
      · omega
      · exact Or.inl (Nat.le_of_ble_eq_true h4)
      · exact Or.inr (Nat.le_of_ble_eq_true h4)
  refine ⟨h0.1.1.1, h0.1.1.2, h0.1.2, h0.2, fun v hv hv0 => ((key v hv).1 hv0).1,
    fun v hv hv0 => ((key v hv).1 hv0).2.1, fun v hv hv0 => ((key v hv).1 hv0).2.2.1,
    fun v hv hv0 => ((key v hv).1 hv0).2.2.2,
    fun v hv => (key v hv).2.1, fun v hv g h1 h2 h3 => ?_⟩
  rcases (key v hv).2.2.2 g h1 h2 with h4 | h4
  · have := (key _ h3).2.2.1
    omega
  · exact h4

/-- The collision that `ownOk` finds. -/
theorem own_clash {p : P} {D : Data} (hF : NodeFacts p D) (hk : 4 ≤ p.k) {u : Nat} {gs : List Nat}
    (hu : Rep D u gs) (h : D.ownOk p u = true) :
    ∃ dl i1 j1 j2, dl = (if D.limA u % (p.k - 3) = 0 then 2 else 0) ∧
      clash p.k (rawW p.k gs ++ stream p.k (D.limA u)) dl i1 j1
        (rawW p.k gs ++ stream p.k (D.limA u)).length j2 = true := by
  unfold Data.ownOk at h
  obtain ⟨i1, hi1, h⟩ := anyBelow_spec h
  rw [Bool.and_eq_true, word_eq hF.par_lt hu D.N [] (hu.lt hF.pos).le, List.append_nil] at h
  obtain ⟨hlt, h⟩ := h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, bne_iff_ne] at hlt
  obtain ⟨j1, _, h⟩ := anyBelow_spec h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hj1, h⟩, h3⟩ := h
  rw [List.contains_iff_mem, List.mem_map] at h
  obtain ⟨j2, hj2, h⟩ := h
  rw [List.mem_range] at hj2
  simp only [Bool.or_eq_true, Nat.blt_eq] at h3
  have hgs : (if (u == 0) = true then 0 else p.k - 4) ≤ (if gs = [] then 0 else p.k - 4) := by
    by_cases hu0 : u = 0
    · simp [hu0]
    · cases hu with
      | root => exact absurd rfl hu0
      | step => simp [hu0]
  have hlen := raw_length p.k gs
  let ws := rawW p.k gs ++ stream p.k (D.limA u)
  have hwl : ws.length = (rawW p.k gs).length + D.limA u := by simp [ws, stream_length]
  have hne : u ≠ 0 → gs ≠ [] := by
    intro hu0
    cases hu with
    | root => exact absurd rfl hu0
    | step => simp
  have hnil : gs = [] → i1 + 1 ≤ D.limA u := by
    intro h0
    rcases hlt with hlt | hlt
    · simp only [h0, ↓reduceIte] at hgs; omega
    · exact absurd h0 (hne hlt.1)
  have htake : ws.take i1 = stream p.k i1 := by
    have h4 : stream p.k i1 <+: ws :=
      raw_prefix p.k _ (Or.inl (by omega)) (fun h0 => by have := hnil h0; omega)
    have h5 := List.prefix_iff_eq_take.mp h4
    rw [stream_length] at h5; exact h5.symm
  have hdef : j1 < p.k - 1 - (ws.getD i1 (0, 0)).1 := by
    by_cases hA : i1 < p.k - 4 ∨ 0 < gs.headD 1
    · have h4 : stream p.k (i1 + 1) <+: ws :=
        raw_prefix p.k _ (by
          rcases hA with hA | hA
          · exact Or.inl (by omega)
          · exact Or.inr ⟨hA, by omega⟩) hnil
      obtain ⟨y, hy⟩ := h4
      have h5 : ws.getD i1 (0, 0) = (if i1 = 0 then 2 else 0, 4) := by
        rw [← hy, stream_succ, List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [stream_length])]
        rw [stream_length, Nat.mod_eq_of_lt hi1]; simp
      rw [h5]
      by_cases h6 : i1 = 0 <;> simp [h6] at hj1 ⊢ <;> omega
    · have h4 := raw_def_le p.k gs (D.limA u) i1
      have h5 : j1 < p.k - 3 := by
        rcases h3 with (h3 | h3) | h3
        · exact absurd (Or.inl h3) hA
        · exact h3
        · exact absurd (Or.inr h3) hA
      show j1 < p.k - 1 - ((rawW p.k gs ++ stream p.k (D.limA u)).getD i1 (0, 0)).1
      omega
  refine ⟨_, i1, j1, j2, rfl, ?_⟩
  unfold clash
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, lt_irrefl, ↓reduceIte, le_refl, and_true]
  refine ⟨⟨⟨?_, hdef⟩, ?_⟩, ?_⟩
  · show i1 < ws.length
    rcases hlt with hlt | hlt
    · omega
    · have h7 := (raw_prefix p.k (D.limA u) (Or.inr ⟨hlt.2, show i1 + 1 ≤ p.k - 3 by omega⟩) hnil).length_le
      rw [stream_length] at h7; exact h7
  · simpa using hj2
  · have h6 : (ws.drop i1).take (ws.length - i1) = ws.drop i1 :=
      List.take_of_length_le (by rw [List.length_drop])
    show GapEval.canon p.k (GapEval.pieceAdvance p.k j1 (GapEval.walk p.k (ws.take i1) (TropicEval.idc p.k))) =
      GapEval.canon p.k (GapEval.pieceAdvance p.k j2 (GapEval.walk p.k ((ws.drop i1).take (ws.length - i1))
        (GapEval.walk p.k (ws.take i1) (TropicEval.idc p.k))))
    rw [h6, ← walk_append, List.take_append_drop, htake]
    rw [code_eq hF.code0 hF.code_ok hu, ← walk_append] at h
    exact h.symm

/-- After the word of `u` at most `lim u` pieces of perfect sections can follow. -/
theorem lim_spec {p : P} {D : Data} (hF : NodeFacts p D) (hk : 4 ≤ p.k) (hk15 : p.k ≤ 15)
    {L : List (List (List Nat))} (hchain : S.IsWChain p.k L) {ts : List (Nat × Nat)}
    (hmatch : MatchesWord p.k ts L) :
    ∀ (M u : Nat) (gs : List Nat) (n : Nat), mu gs ≤ M → Rep D u gs →
      rawW p.k gs ++ stream p.k n <:+: ts → n ≤ D.limA u := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro u gs n hM hu hinf
    have own : D.ownOk p u = true → n ≤ D.limA u := by
      intro ho
      by_contra hlt
      have hpre : rawW p.k gs ++ stream p.k (D.limA u + 1) <+: rawW p.k gs ++ stream p.k n :=
        (List.prefix_append_right_inj _).mpr (stream_prefix p.k (by omega))
      have hinf' := hpre.isInfix.trans hinf
      obtain ⟨dl, i1, j1, j2, hdl, hcl⟩ := own_clash hF hk hu ho
      refine infix_clash (t := 4) (by omega) hk15 hchain hmatch hcl ?_
      rw [stream_succ, ← List.append_assoc, ← hdl] at hinf'
      exact hinf'
    by_cases hu0 : u = 0
    · subst hu0; exact own hF.own0
    · have huN := hu.lt hF.pos
      rcases hF.lim_ok u huN hu0 with h | h
      · obtain ⟨gs', h1, h2, h3⟩ := failOk_all hF.fail_eq (mu gs) u gs hu (le_refl _) hu0
        have hsuf : rawW p.k gs' ++ stream p.k n <:+ rawW p.k gs ++ stream p.k n := by
          obtain ⟨x, hx⟩ := h2.raw (k := p.k)
          exact ⟨x, by rw [← List.append_assoc, hx]⟩
        exact (ih (mu gs') (by omega) _ gs' n (le_refl _) h1 (hsuf.isInfix.trans hinf)).trans h
      · exact own h

end SuperpermLowerBounds.Tropic.Gap
