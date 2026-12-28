import GapCert
import GapTree

/-!
# The collisions at the ends of the forbidden words

The entry word after a gap word is a product of tables, one for each letter (`GapAct`).
-/

namespace SuperpermLowerBounds.Tropic.GapA

open Hunter PreimageChain SuperpermutationBounds S ChainC
open GapEval Gap GapPack

/-- `sg` is the rearrangement along the pieces `w`, and `sh` lists its shifts. -/
def IsTab (k : Nat) (w : List (Nat × Nat)) (sh : List Nat) : Prop :=
  ∀ v : List Nat, v.length = k → (∀ a ∈ v, a < 16) → walkWordFast k w (code v) = act sh (code v)

noncomputable def tabB (k : Nat) (w : List (Nat × Nat)) (sg sh : List Nat) : Bool :=
  Nat.beq (walkWordFast k w (idc k)) (code sg) && (decide (sg.length = k) &&
    (sg.all (fun s => Nat.ble 1 s && Nat.ble s k) && decide (sh = sg.map fun s => 4 * (k - s))))

theorem tabB_spec {k : Nat} (hk : 3 ≤ k) (hk15 : k ≤ 15) {w : List (Nat × Nat)} {sg sh : List Nat}
    (h : tabB k w sg sh = true) : IsTab k w sh := by
  unfold tabB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2, h3, rfl⟩ := h
  exact fun v hv hd => (moves_walk hk w).eq_act hk15 h2 h3 (Nat.eq_of_beq_eq_true h1) hv hd

/-- The product of the tables of the first `n` letters of `x`. -/
noncomputable def prod (sh : Nat → List Nat) (n x c : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ c => c)
    (fun _ ih x c => force (x >>> 40) fun x' => force (act (sh (x % 2 ^ 40)) c) fun c' => ih x' c') n x c

theorem prod_succ (sh : Nat → List Nat) (n x c : Nat) :
    prod sh (n + 1) x c = prod sh n (x >>> 40) (act (sh (x % 2 ^ 40)) c) := by
  show force (x >>> 40) (fun x' => force (act (sh (x % 2 ^ 40)) c) fun c' => prod sh n x' c') = _
  simp only [force_eq]

/-- `fld` with raw operations: a kernel need not unfold instances. -/
def fldF (x i : Nat) : Nat := Nat.mod (Nat.shiftRight x (Nat.mul (nat_lit 40) i)) (nat_lit 1099511627776)

theorem fldF_eq (x i : Nat) : fldF x i = fld x i := rfl

/-- `act` with raw operations. -/
noncomputable def actF (sh : List Nat) (c : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun a => a) (fun s _ ih a =>
    ih (Nat.add (Nat.mul a (nat_lit 16)) (Nat.mod (Nat.shiftRight c s) (nat_lit 16)))) sh (nat_lit 0)

theorem actF_eq (sh : List Nat) (c : Nat) : actF sh c = act sh c := by
  have key : ∀ (sh : List Nat) (a : Nat), (List.rec (motive := fun _ => Nat → Nat) (fun a => a) (fun s _ ih a =>
    ih (Nat.add (Nat.mul a (nat_lit 16)) (Nat.mod (Nat.shiftRight c s) (nat_lit 16)))) sh a : Nat) =
      sh.foldl (fun a s => a * 16 + (c >>> s) % 16) a := by
    intro sh
    induction sh with
    | nil => intro a; rfl
    | cons s sh ih => intro a; exact ih _
  exact key sh 0

/-- `prod`, read by position. The kernel's cache tells big numbers apart by their last 64 bits only, so
shifting the word step by step (as `prod` does) would fill the cache with entries that look alike. -/
noncomputable def prodI (sh : Nat → List Nat) (x n i c : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ c => c)
    (fun _ ih i c => force (fldF x i) fun g => force (actF (sh g) c) fun c' => force (Nat.succ i) fun i' => ih i' c') n i c

theorem prodI_eq (sh : Nat → List Nat) (x : Nat) : ∀ n i c, prodI sh x n i c = prod sh n (x >>> (40 * i)) c
  | 0, _, _ => rfl
  | n + 1, i, c => by
    have h : prodI sh x (n + 1) i c =
        force (fldF x i) (fun g => force (actF (sh g) c) fun c' => force (Nat.succ i) fun i' => prodI sh x n i' c') := rfl
    rw [h, force_eq, force_eq, force_eq, actF_eq, fldF_eq, prodI_eq sh x n (i + 1), prod_succ, ← Nat.shiftRight_add,
      show 40 * (i + 1) = 40 * i + 40 by ring]
    rfl

theorem fld_shift (x j : Nat) : fld (x >>> 40) j = fld x (1 + j) := by
  unfold fld
  rw [← Nat.shiftRight_add]
  congr 2; ring

theorem prod_eq {k : Nat} (hk : 3 ≤ k) {sh : Nat → List Nat} {G : Nat}
    (ht : ∀ g < G, IsTab k (stream k (pl k g)) (sh g)) :
    ∀ (n x : Nat) (v : List Nat), v.length = k → (∀ a ∈ v, a < 16) → (∀ j < n, fld x j < G) →
      ∃ u : List Nat, u.length = k ∧ (∀ a ∈ u, a < 16) ∧ prod sh n x (code v) = code u ∧
        walkWordFast k (rawA k ((List.range n).map (fld x))) (code v) = code u
  | 0, x, v, hv, hd, _ => ⟨v, hv, hd, rfl, rfl⟩
  | n + 1, x, v, hv, hd, hx => by
    have h0 : fld x 0 = x % 2 ^ 40 := by simp [fld]
    have hg := hx 0 (by omega)
    obtain ⟨F, a, b, _⟩ := moves_walk hk (stream k (pl k (fld x 0)))
    have h1 := ht _ hg v hv hd
    have h2 := b v hv hd
    simp only at h2
    obtain ⟨u, u1, u2, u3, u4⟩ := prod_eq hk ht n (x >>> 40) (F v) (a v hv).1
      (fun z hz => hd z ((a v hv).2 z hz)) (fun j hj => by rw [fld_shift]; exact hx _ (by omega))
    refine ⟨u, u1, u2, ?_, ?_⟩
    · rw [prod_succ, ← h0, ← h1, h2, u3]
    · rw [List.range_succ_eq_map, List.map_cons, List.map_map, ← List.singleton_append, rawA_append,
        walkWordFast_append, rawA_single, h2, ← u4]
      congr 3
      funext j
      rw [fld_shift]; simp [Nat.add_comm]

noncomputable def canonK (k c : Nat) : Nat := S.rotl k c (k - 1 - place k k c)

theorem canonK_eq (k c : Nat) : GapEval.canon k c = canonK k c := by
  unfold GapEval.canon canonK; rw [grotl_eq]

/-- A collision of the first section with what follows the word. -/
theorem own_clash' {k : Nat} {gs : List Nat} {c : Nat} {r : List Nat} (hgs : gs = c :: r) {L i1 j1 j2 : Nat}
    (hi1 : i1 < k - 3) (hlt : i1 < pl k c) (hj1 : j1 < k - 1 - (if i1 = 0 then 2 else 0))
    (hj2 : j2 < k - 1 - (if L % (k - 3) = 0 then 2 else 0))
    (h : canonK k (pieceAdvance k j1 (walkWordFast k (stream k i1) (S.idc k))) =
      canonK k (pieceAdvance k j2 (walkWordFast k (stream k L) (walkWordFast k (rawA k gs) (S.idc k))))) :
    clash k (rawA k gs ++ stream k L) (if L % (k - 3) = 0 then 2 else 0) i1 j1
      (rawA k gs ++ stream k L).length j2 = true := by
  let ws := rawA k gs ++ stream k L
  have h4 : stream k (i1 + 1) <+: ws := by
    refine (stream_prefix k (show i1 + 1 ≤ pl k c by omega)).trans ?_
    simp only [ws, hgs, rawA, List.flatMap_cons, List.append_assoc]
    exact List.prefix_append _ _
  have htake : ws.take i1 = stream k i1 := by
    have h5 := List.prefix_iff_eq_take.mp ((stream_prefix k (show i1 ≤ i1 + 1 by omega)).trans h4)
    rw [stream_length] at h5; exact h5.symm
  have hdef : j1 < k - 1 - (ws.getD i1 (0, 0)).1 := by
    obtain ⟨y, hy⟩ := h4
    have h5 : ws.getD i1 (0, 0) = (if i1 = 0 then 2 else 0, 4) := by
      rw [← hy, stream_succ, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [stream_length])]
      rw [stream_length, Nat.mod_eq_of_lt hi1]; simp
    rw [h5]
    exact hj1
  unfold clash
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, lt_irrefl, ↓reduceIte, le_refl, and_true]
  refine ⟨⟨⟨?_, hdef⟩, hj2⟩, ?_⟩
  · have h7 := h4.length_le
    rw [stream_length] at h7; exact h7
  · have h6 : (ws.drop i1).take (ws.length - i1) = ws.drop i1 :=
      List.take_of_length_le (by rw [List.length_drop])
    show GapEval.canon k (GapEval.pieceAdvance k j1 (GapEval.walk k (ws.take i1) (TropicEval.idc k))) =
      GapEval.canon k (GapEval.pieceAdvance k j2 (GapEval.walk k ((ws.drop i1).take (ws.length - i1))
        (GapEval.walk k (ws.take i1) (TropicEval.idc k))))
    simp only [canonK_eq, gpieceAdvance_eq, walk_eq, Native.idc_eq]
    rw [h6, ← walkWordFast_append, List.take_append_drop, htake, h, walkWordFast_append]

theorem limOk_of_clash {k : Nat} (hk : 4 ≤ k) (hk15 : k ≤ 15) {gs : List Nat} {L i1 j1 j2 : Nat}
    (h : clash k (rawA k gs ++ stream k L) (if L % (k - 3) = 0 then 2 else 0) i1 j1
      (rawA k gs ++ stream k L).length j2 = true) : LimOk k gs L := by
  intro Ls hc ts hm n hinf
  by_contra hlt
  have hpre : rawA k gs ++ stream k (L + 1) <+: rawA k gs ++ stream k n :=
    (List.prefix_append_right_inj _).mpr (stream_prefix k (by omega))
  have hinf' := hpre.isInfix.trans hinf
  refine infix_clash (t := 4) (by omega) hk15 hc hm h ?_
  rw [stream_succ, ← List.append_assoc] at hinf'
  exact hinf'

/-- The tables: `gt` for the gaps below `G`, `lt` for the first pieces of perfect sections. -/
structure Tabs (k : Nat) where
  G : Nat
  M : Nat
  gt : Nat → List Nat
  lt : Nat → List Nat
  hg : ∀ g < G, IsTab k (stream k (pl k g)) (gt g)
  hl : ∀ l < M, IsTab k (stream k l) (lt l)

/-- The collision at the end of word `i`, with witness `i1`, `j1`, `j2`. -/
noncomputable def ownB (k : Nat) (gt lt : Nat → List Nat) (G M : Nat) (D : Dat) (i i1 j1 j2 : Nat) : Bool :=
  let n := D.len i
  let x := D.C i
  Nat.blt 0 n && (small 6 n (slice x 0 n) && (Nat.ble 64 G &&
  (Nat.blt i1 (k - 3) && (Nat.blt i1 M &&
  (Nat.blt i1 (pl k (fld x 0)) && (Nat.blt j1 (k - 1 - (bif Nat.beq i1 0 then 2 else 0)) &&
  force (fld (D.Q i) n % 256) fun L => Nat.blt L M &&
    (Nat.blt j2 (k - 1 - (bif Nat.beq (L % (k - 3)) 0 then 2 else 0)) &&
    force (prodI gt x n 0 (S.idc k)) fun e => force (act (lt L) e) fun e2 =>
      force (act (lt i1) (S.idc k)) fun e1 =>
      Nat.beq (canonK k (pieceAdvance k j1 e1)) (canonK k (pieceAdvance k j2 e2)))))))))

theorem bif_beq (a b x y : Nat) : (bif Nat.beq a b then x else y) = if a = b then x else y := by
  by_cases h : a = b
  · subst h; simp
  · have : Nat.beq a b = false := by rw [Bool.eq_false_iff]; intro h'; exact h (Nat.eq_of_beq_eq_true h')
    simp [h, this]

theorem ownB_spec {k : Nat} (hk : 4 ≤ k) (hk15 : k ≤ 15) (T : Tabs k) {D : Dat} {i i1 j1 j2 : Nat}
    (h : ownB k T.gt T.lt T.G T.M D i i1 j1 j2 = true) : LimOk k (D.word i (D.len i)) (D.lim i (D.len i)) := by
  unfold ownB at h
  simp only [force_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, beqN, bif_beq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rw [slice_eq_pack] at h2
  have s2 := small_spec (by norm_num) (fun j _ => fld_lt _ _) h2
  have hu : (List.range' 1 k).length = k := by simp
  have hum : ∀ x ∈ List.range' 1 k, x < 16 := by intro x hx; simp at hx; omega
  obtain ⟨u, u1, u2, u3, u4⟩ := prod_eq (by omega) T.hg (D.len i) (D.C i) _ hu hum
    (fun j hj => lt_of_lt_of_le (by have := s2 j hj; simpa using this) h3)
  rw [← idc_code] at u3 u4
  obtain ⟨r, hr⟩ : ∃ r, D.word i (D.len i) = fld (D.C i) 0 :: r := by
    obtain ⟨n, hn⟩ : ∃ n, D.len i = n + 1 := ⟨D.len i - 1, by omega⟩
    rw [hn, Dat.word, List.range_succ_eq_map]; exact ⟨_, rfl⟩
  refine limOk_of_clash (by omega) hk15 (own_clash' hr h4 h6 h7 h9 ?_)
  · rw [show walkWordFast k (rawA k (D.word i (D.len i))) (S.idc k) = code u from u4,
      show walkWordFast k (stream k (D.lim i (D.len i))) (code u) = act (T.lt (D.lim i (D.len i))) (code u) from
        T.hl _ h8 u u1 u2]
    rw [show walkWordFast k (stream k i1) (S.idc k) = act (T.lt i1) (S.idc k) by
      rw [idc_code]; exact T.hl _ h5 _ hu hum]
    rw [prodI_eq, Nat.mul_zero, Nat.shiftRight_zero, u3] at h10
    exact h10

/-- A witness of a collision. -/
structure Wt where
  i : Nat
  j : Nat
  j' : Nat

noncomputable def ownsB (k : Nat) (gt lt : Nat → List Nat) (G M : Nat) (D : Dat) (i : Nat) (ls : List Wt) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w _ ih i => ownB k gt lt G M D i w.i w.j w.j' && force (i + 1) ih) ls i

theorem ownsB_spec' {k : Nat} (hk : 4 ≤ k) (hk15 : k ≤ 15) (T : Tabs k) {D : Dat} : ∀ (ls : List Wt) (a : Nat),
    ownsB k T.gt T.lt T.G T.M D a ls = true →
    ∀ i, a ≤ i → i < a + ls.length → LimOk k (D.word i (D.len i)) (D.lim i (D.len i))
  | [], a, _, i, h1, h2 => by simp at h2; omega
  | w :: ls, a, h, i, h1, h2 => by
    have h : (ownB k T.gt T.lt T.G T.M D a w.i w.j w.j' && force (a + 1) (fun a => ownsB k T.gt T.lt T.G T.M D a ls)) = true := h
    rw [force_eq] at h
    rw [Bool.and_eq_true] at h
    by_cases h3 : i = a
    · subst h3; exact ownB_spec hk hk15 T h.1
    · exact ownsB_spec' hk hk15 T ls (a + 1) h.2 i (by omega) (by simp only [List.length_cons] at h2; omega)

theorem ownsB_spec {k : Nat} (hk : 4 ≤ k) (hk15 : k ≤ 15) (T : Tabs k) {D : Dat} {ls : List Wt} {a b : Nat}
    (h : (Nat.beq b (a + ls.length) && ownsB k T.gt T.lt T.G T.M D a ls) = true) :
    ∀ i, a ≤ i → i < b → LimOk k (D.word i (D.len i)) (D.lim i (D.len i)) := by
  rw [Bool.and_eq_true, beqN] at h
  intro i h1 h2
  exact ownsB_spec' hk hk15 T ls a h.2 i h1 (by omega)

end SuperpermLowerBounds.Tropic.GapA
