import LowerBounds.TropicFast
import TropicEval

/-!
# Soundness of the compiled certificate checker

`TropicEval.checkAll p D = true` implies the lower bound of Theorem C with slope `p.cn / p.q` and
constant `p.bn / p.q`: the arrays `D` are read as a `TropicCert` (`mkCert`), and each compiled check
is proved to give the corresponding field of `CertValid`. The bound then follows from Stefan
Djokovic's `covers_length_ge_boundC_of_tropic`.
-/

namespace SuperpermLowerBounds.Tropic

open TropicEval (Params Data)

namespace Native

/-! ### The computable copies agree with the definitions used in the proofs -/

theorem pw_eq (n : Nat) : TropicEval.pw n = S.pw n := by
  show 1 <<< (4 * n) = 16 ^ n
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]

theorem idc_eq (n : Nat) : TropicEval.idc n = S.idc n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [S.idc_succ, ← ih]; rfl

theorem exc_eq (k c : Nat) : TropicEval.exc k c = S.exc k c := by
  unfold TropicEval.exc; rw [pw_eq]; rfl

theorem doorc_eq (k c : Nat) : TropicEval.doorc k c = S.doorc k c := by
  unfold TropicEval.doorc; simp only [pw_eq]; rfl

theorem rotl_eq (k c i : Nat) : TropicEval.rotl k c i = S.rotl k c i := by
  unfold TropicEval.rotl; simp only [pw_eq]; rfl

theorem canon_eq (k c : Nat) : TropicEval.canon k c = S.canon k c := by
  unfold TropicEval.canon; rw [rotl_eq]; rfl

theorem w3Code_eq (k y t : Nat) : TropicEval.w3Code k y t = w3Code k y t := by
  unfold TropicEval.w3Code w3Code; simp only [pw_eq]
  rcases t with _ | _ | _ | _ | t <;> rfl

theorem pieceAdvance_eq (k r c : Nat) : TropicEval.pieceAdvance k r c = pieceAdvance k r c := by
  unfold TropicEval.pieceAdvance pieceAdvance; rw [rotl_eq]

theorem stepPiece_eq (k d t cur : Nat) : TropicEval.stepPiece k d t cur = stepPiece k d t cur := by
  unfold TropicEval.stepPiece stepPiece; rw [w3Code_eq, exc_eq, pieceAdvance_eq]

theorem walkFull_eq' (k m cur : Nat) :
    TropicEval.walkFull k m cur = walkWordFast k (List.replicate m (0, 4)) cur := by
  induction m generalizing cur with
  | zero => rfl
  | succ m ih =>
    rw [TropicEval.walkFull, ih, stepPiece_eq, List.replicate_succ]; rfl

theorem walkLetter_eq' (k : Nat) (s : Nat × Nat × Nat) (cur : Nat) :
    TropicEval.walkLetter k s cur = walkWordFast k (expandSym s.1 s.2.1 s.2.2) cur := by
  rw [TropicEval.walkLetter, stepPiece_eq, walkFull_eq', expandSym, walkWordFast_append]; rfl

/-- The search trees of the two developments. -/
def toTr : TropicEval.Tr → S.Tr
  | .leaf => .leaf
  | .node l x r => .node (toTr l) x (toTr r)

theorem mem_eq (T : TropicEval.Tr) (x : Nat) : S.Tr.mem (toTr T) x = T.mem x := by
  induction T with
  | leaf => rfl
  | node l key r il ir => rw [toTr, S.Tr.mem_node, il, ir]; rfl

theorem ins_eq (T : TropicEval.Tr) (x : Nat) : S.Tr.ins (toTr T) x = toTr (T.ins x) := by
  induction T with
  | leaf => rfl
  | node l key r il ir =>
    rw [toTr, S.Tr.ins_node, il, ir, TropicEval.Tr.ins]
    cases Nat.ble key x <;> rfl

theorem walkPieceC_eq (k : Nat) : ∀ (n cur : Nat) (T : TropicEval.Tr),
    walkPieceC k n cur (toTr T) =
      ((TropicEval.walkPieceC k n cur T).1, (TropicEval.walkPieceC k n cur T).2.1,
        toTr (TropicEval.walkPieceC k n cur T).2.2)
  | 0, cur, T => rfl
  | 1, cur, T => by
    simp only [walkPieceC, TropicEval.walkPieceC, mem_eq, canon_eq, ins_eq]
    cases T.mem (S.canon k cur) <;> rfl
  | n + 2, cur, T => by
    simp only [walkPieceC, TropicEval.walkPieceC, mem_eq, canon_eq, ins_eq, doorc_eq, exc_eq]
    cases T.mem (S.canon k cur)
    · exact walkPieceC_eq k (n + 1) _ _
    · rfl

theorem walkWordC_eq (k : Nat) : ∀ (w : List (Nat × Nat)) (cur : Nat) (T : TropicEval.Tr),
    walkWordC k w cur (toTr T) =
      ((TropicEval.walkWordC k w cur T).1, (TropicEval.walkWordC k w cur T).2.1,
        toTr (TropicEval.walkWordC k w cur T).2.2)
  | [], cur, T => rfl
  | (d, t) :: rest, cur, T => by
    simp only [walkWordC, TropicEval.walkWordC, walkPieceC_eq, w3Code_eq, exc_eq]
    rcases TropicEval.walkPieceC k (k - 1 - d) cur T with ⟨col, e, T'⟩
    cases col
    · exact walkWordC_eq k rest _ _
    · rfl

theorem wordCollides_eq (k : Nat) (w : List (Nat × Nat)) :
    wordCollides k w = TropicEval.wordCollides k w := by
  have h := walkWordC_eq k w (S.idc k) .leaf
  unfold wordCollides TropicEval.wordCollides
  rw [idc_eq]
  change walkWordC k w (S.idc k) S.Tr.leaf = _ at h
  rw [h]
  simp only [mem_eq, canon_eq]

theorem allBelow_spec {p : Nat → Bool} : ∀ {n : Nat}, TropicEval.allBelow p n = true → ∀ i < n, p i = true
  | 0, _, i, h => by omega
  | n + 1, h, i, hi => by
    rw [TropicEval.allBelow] at h
    split at h
    · next hp =>
      by_cases he : i = n
      · rw [he]; exact hp
      · exact allBelow_spec h i (by omega)
    · exact absurd h (by simp)

theorem allBelow_of {p : Nat → Bool} : ∀ {n : Nat}, (∀ i < n, p i = true) → TropicEval.allBelow p n = true
  | 0, _ => rfl
  | n + 1, h => by
    rw [TropicEval.allBelow, ite_eq_left (h n (by omega))]
    exact allBelow_of fun i hi => h i (by omega)

theorem checkRangeAux_of {lo : Nat} {p : Nat → Bool} : ∀ {n : Nat}, (∀ i < n, p (lo + i) = true) →
    checkRangeAux lo p n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [checkRangeAux, Bool.and_eq_true]
    exact ⟨h n (by omega), checkRangeAux_of fun i hi => h i (by omega)⟩

theorem checkRangeChunked_of {len : Nat} {p : Nat → Bool} (h : ∀ i < len, p i = true) :
    checkRangeChunked 0 len p = true := by
  unfold checkRangeChunked
  simp only [Bool.and_eq_true]
  refine ⟨checkRangeAux_of fun b hb => ?_, checkRangeAux_of fun i hi => ?_⟩
  · exact checkRangeAux_of fun i hi => h _ (by omega)
  · exact h _ (by omega)

/-! ### The arrays as a certificate -/

/-- A shifted potential, `0` for unreachable. -/
def dec (x : Nat) : Option Nat := if x == 0 then none else some x

theorem oLeN_dec (a b : Nat) : oLeN (dec a) (dec b) = TropicEval.sLe a b := by
  unfold dec TropicEval.sLe
  cases a <;> cases b <;> simp [oLeN]

theorem oStepLeN_dec (a pos neg b : Nat) :
    oStepLeN (dec a) pos neg (dec b) = TropicEval.sStep a pos neg b := by
  unfold dec TropicEval.sStep
  cases a <;> cases b <;> simp [oStepLeN]

def toRes : TropicEval.Edge → EdgeRes
  | .alive v s => .alive v s
  | .dead i => .dead i

/-- The certificate that the arrays describe. -/
def mkCert (p : Params) (D : Data) : TropicCert where
  k := p.k
  D_track := p.Dt
  cn := p.cn
  bn := p.bn
  q := p.q
  A := p.A
  bias := p.bias
  ALPHA := D.nA
  V := D.V
  numCegar := D.forb.size
  symInfo := D.infoAt
  symId := fun m d t =>
    match D.sid.getD ((m * (p.Dt + 1) + d) * 5 + t) 0 with
    | 0 => none
    | a + 1 => some a
  d1State := fun a => D.d1.getD a 0
  stD0 := D.isD0
  stPsi := fun u f => dec (D.psiAt u f)
  stPar := fun u => D.par.getD u 0
  stSym := fun u => D.sym.getD u 0
  stFail := fun u => D.fail.getD u 0
  stFailSteps := fun u => D.fsteps.getD u 0
  maxPsi := fun s f => dec (D.mxAt s f)
  cegarForb := fun i => ((D.forbAt i).a :: D.grp.getD (D.forbAt i).g []).reverse
  cegarWit := fun i => ((D.forbAt i).i1, (D.forbAt i).j1, (D.forbAt i).i2, (D.forbAt i).j2)
  pairMode := fun s a => D.pm.getD (s * D.nA + a) 0
  ovList := fun s => D.ovl.getD s []
  ovMap := fun u =>
    if u = 0 then [] else (D.ovl.getD (D.sym.getD u 0) []).map fun a => (a, toRes (D.edge u a))

variable {p : Params} {D : Data}

theorem nxF_eq (f m d : Nat) : TropicEval.nxF f m d = nextF f m d := rfl

theorem edgePsi_eq (src : Nat → Nat) (a v : Nat) :
    edgePsiCheck (mkCert p D) (fun f => dec (src f)) a v = TropicEval.edgePsi p D src a v := by
  unfold edgePsiCheck TropicEval.edgePsi
  simp only [mkCert, oStepLeN_dec, nxF_eq]
  rcases nextF 0 (D.infoAt a).1 (D.infoAt a).2.1 with _ | _ <;>
  rcases nextF 1 (D.infoAt a).1 (D.infoAt a).2.1 with _ | _ <;>
  rcases nextF 2 (D.infoAt a).1 (D.infoAt a).2.1 with _ | _ <;> rfl

theorem failIter_eq (n u : Nat) :
    failIter (mkCert p D) n u = TropicEval.failIter D.fail n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [failIter, ih]; rfl

theorem matchesRevPref_eq : ∀ (w : List Nat) (u : Nat),
    matchesRevPref (mkCert p D) u w = TropicEval.matchesRevPref D u w
  | [], u => by cases u <;> rfl
  | _ :: _, 0 => rfl
  | s :: rest, u + 1 => by
    have h := matchesRevPref_eq rest (D.par.getD (u + 1) 0)
    show (D.sym.getD (u + 1) 0 == s && matchesRevPref (mkCert p D) (D.par.getD (u + 1) 0) rest) = _
    rw [h]; rfl

theorem endOk_eq (u f : Nat) : endBoundCheck (mkCert p D) u f = TropicEval.endOk p D u f := by
  unfold endBoundCheck TropicEval.endOk
  simp only [mkCert, dec]
  by_cases h : (D.psiAt u f == 0) = true
  · simp [h]
  · rw [Bool.not_eq_true] at h
    simp only [h]; rfl

theorem state_of (hbias : 1 ≤ p.bias) {u : Nat} (h : TropicEval.stateOk p D u = true) :
    stateCheck (mkCert p D) u = true := by
  unfold TropicEval.stateOk at h
  unfold stateCheck
  simp only [failIter_eq, endOk_eq]
  simp only [mkCert, oStepLeN_dec, oLeN_dec]
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨⟨?_, h.1.2⟩, h.2⟩
  have h1 := h.1.1
  by_cases h0 : (u == 0) = true
  · rw [ite_eq_left h0] at h1 ⊢
    simp only [Bool.and_eq_true] at h1 ⊢
    have hsb : oLeN (some p.bias) (dec (D.psiAt 0 1)) = true := by
      have := h1.1
      unfold TropicEval.sLe at this
      unfold dec
      by_cases hz : D.psiAt 0 1 = 0
      · simp [hz] at this; omega
      · simp [hz] at this ⊢; simp [oLeN]; omega
    exact ⟨⟨by simp [Data.isD0], hsb⟩, h1.2⟩
  · rw [ite_eq_right h0] at h1 ⊢
    simp only [Bool.and_eq_true] at h1 ⊢
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩ := h1
    refine ⟨⟨⟨⟨⟨⟨ha, hb⟩, ?_⟩, hc⟩, hd⟩, he⟩, hf⟩
    unfold Data.isD0
    cases hx : (D.infoAt (D.sym.getD u 0)).2.1 == 0 <;> simp

theorem expandWord_append (info : Nat → Nat × Nat × Nat) (u v : List Nat) :
    expandWord info (u ++ v) = expandWord info u ++ expandWord info v := by
  simp [expandWord]

theorem expandWord_cons (info : Nat → Nat × Nat × Nat) (a : Nat) (v : List Nat) :
    expandWord info (a :: v) =
      expandSym (info a).1 (info a).2.1 (info a).2.2 ++ expandWord info v := by
  simp [expandWord]

theorem length_expandSym (m d t : Nat) : (expandSym m d t).length = m + 1 := by simp [expandSym]

theorem walkFwd_eq (k : Nat) : ∀ (w : List Nat) (L e : Nat),
    TropicEval.walkFwd k D w L e =
      (L + (expandWord D.infoAt w).length, walkWordFast k (expandWord D.infoAt w) e)
  | [], L, e => rfl
  | a :: r, L, e => by
    rw [TropicEval.walkFwd, walkFwd_eq k r, expandWord_cons, List.length_append, length_expandSym,
      walkWordFast_append, walkLetter_eq']
    simp only [Prod.mk.injEq, and_true]
    omega

/-- A collision between a block of the first letter and a block of the last letter (or the block
right after it), from the length of the word before the last letter and the entry code after it. -/
theorem checkWitness_split {k : Nat} {a b : Nat × Nat × Nat} {X Y : List (Nat × Nat)}
    {i1 j1 i2 j2 : Nat} (hX : X = expandSym a.1 a.2.1 a.2.2 ++ Y)
    (hi1 : i1 ≤ a.1) (hL : X.length ≤ i2)
    (hj1 : j1 < k - 1 - if i1 < a.1 then 0 else a.2.1)
    (h : (i2 = X.length + b.1 + 1 ∧ j2 = 0 ∧
        S.canon k (pieceAdvance k j1 (walkWordFast k (List.replicate i1 (0, 4)) (S.idc k))) =
        S.canon k (pieceAdvance k j2 (walkWordFast k (expandSym b.1 b.2.1 b.2.2)
          (walkWordFast k X (S.idc k))))) ∨
      (i2 ≤ X.length + b.1 ∧ (j2 < k - 1 - if i2 - X.length < b.1 then 0 else b.2.1) ∧
        S.canon k (pieceAdvance k j1 (walkWordFast k (List.replicate i1 (0, 4)) (S.idc k))) =
        S.canon k (pieceAdvance k j2 (walkWordFast k (List.replicate (i2 - X.length) (0, 4))
          (walkWordFast k X (S.idc k)))))) :
    checkWitness k (X ++ expandSym b.1 b.2.1 b.2.2) (i1, j1, i2, j2) = true := by
  have hXl : a.1 + 1 ≤ X.length := by rw [hX, List.length_append, length_expandSym]; omega
  have h12 : i1 < i2 := by omega
  have hfirst : X ++ expandSym b.1 b.2.1 b.2.2 =
      expandSym a.1 a.2.1 a.2.2 ++ (Y ++ expandSym b.1 b.2.1 b.2.2) := by
    rw [hX, List.append_assoc]
  have hlen : (X ++ expandSym b.1 b.2.1 b.2.2).length = X.length + b.1 + 1 := by
    rw [List.length_append, length_expandSym]; omega
  generalize hW : X ++ expandSym b.1 b.2.1 b.2.2 = W at *
  have hd1 : (W.getD i1 (0, 0)).1 = if i1 < a.1 then 0 else a.2.1 := by
    rw [hfirst]; exact getD_letter _ _ _ _ _ hi1
  have ht1 : W.take i1 = List.replicate i1 (0, 4) := by
    rw [hfirst]; exact take_letter _ _ _ _ _ hi1
  have hsplit : W.take i2 = W.take i1 ++ (W.drop i1).take (i2 - i1) := by
    rw [← List.take_add]; congr 1; omega
  have hwalk : ∀ c, walkWordFast k ((W.drop i1).take (i2 - i1))
      (walkWordFast k (W.take i1) c) = walkWordFast k (W.take i2) c := by
    intro c; rw [← walkWordFast_append, ← hsplit]
  simp only [checkWitness, hwalk, hd1]
  rw [ht1]
  rcases h with ⟨he, hj2, h⟩ | ⟨hi2, hj2, h⟩
  · have hall : W.take i2 = W := List.take_of_length_le (by omega)
    have hnl : ¬ i2 < W.length := by omega
    have hle : i2 ≤ W.length := by omega
    rw [← walkWordFast_append, hW] at h
    subst hj2
    simp only [hall, hnl, hle, h12, hj1, decide_true, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ite_false, beq_iff_eq]
    exact h
  · have hlt : i2 < W.length := by omega
    have hle : i2 ≤ W.length := by omega
    have hd2 : (W.getD i2 (0, 0)).1 = if i2 - X.length < b.1 then 0 else b.2.1 := by
      have := getD_letter b.1 b.2.1 b.2.2 (i2 - X.length) [] (by omega)
      rw [List.append_nil] at this
      rw [← this, ← hW, List.getD_eq_getElem?_getD, List.getElem?_append_right hL,
        List.getD_eq_getElem?_getD]
    have ht2 : W.take i2 = X ++ List.replicate (i2 - X.length) (0, 4) := by
      have := take_letter b.1 b.2.1 b.2.2 (i2 - X.length) [] (by omega)
      rw [List.append_nil] at this
      rw [← this, ← hW, List.take_append, List.take_of_length_le hL]
    rw [← walkWordFast_append, ← ht2] at h
    simp only [hd2, hlt, hle, h12, hj1, hj2, decide_true, Bool.and_self, Bool.not_true, ite_true,
      Bool.false_eq_true, ite_false, beq_iff_eq]
    exact h

theorem forb_of (hg : ∀ g < D.grp.size, TropicEval.grpOk p.k D g = true) {i : Nat}
    (h : TropicEval.forbOk p.k D i = true) :
    checkWitness p.k (expandWord D.infoAt ((mkCert p D).cegarForb i)) ((mkCert p D).cegarWit i) =
      true := by
  unfold TropicEval.forbOk at h
  generalize hw : D.forbAt i = w at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hgs, hi1⟩, hL⟩, hj1⟩, hc⟩ := h
  have hgo := hg w.g (by omega)
  unfold TropicEval.grpOk at hgo
  simp only [walkFwd_eq, Bool.and_eq_true, beq_iff_eq, Nat.zero_add, idc_eq] at hgo
  obtain ⟨⟨hne, hgL⟩, hgE⟩ := hgo
  generalize hG : D.grp.getD w.g [] = G at *
  have hne' : G ≠ [] := by rintro rfl; simp at hne
  obtain ⟨G', a0, rfl⟩ : ∃ G' a0, G = G' ++ [a0] :=
    ⟨G.dropLast, G.getLast hne', (List.dropLast_append_getLast hne').symm⟩
  have hlast : (G' ++ [a0]).getLastD 0 = a0 := by simp
  rw [hlast] at hi1 hj1
  show checkWitness p.k (expandWord D.infoAt ((D.forbAt i).a :: D.grp.getD (D.forbAt i).g []).reverse)
    ((D.forbAt i).i1, (D.forbAt i).j1, (D.forbAt i).i2, (D.forbAt i).j2) = true
  rw [hw, hG, List.reverse_cons, expandWord_append]
  have hone : expandWord D.infoAt [w.a] =
      expandSym (D.infoAt w.a).1 (D.infoAt w.a).2.1 (D.infoAt w.a).2.2 := by
    rw [expandWord_cons]; simp [expandWord]
  rw [hone]
  rw [hgL] at hc hL
  rw [hgE] at hc
  refine checkWitness_split (a := D.infoAt a0) (Y := expandWord D.infoAt G'.reverse) ?_ hi1 hL
    (by omega) ?_
  · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, expandWord_cons]
  · simp only [canon_eq, pieceAdvance_eq, walkFull_eq', walkLetter_eq', idc_eq] at hc
    split at hc
    · next he =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc he
      exact Or.inl ⟨he, hc.1, hc.2⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hc
      exact Or.inr ⟨hc.1.1, by omega, hc.2⟩

theorem flen_of (h : ∀ u < D.V, TropicEval.flenOk D u = true) :
    ∀ u < D.V, TropicEval.failIter D.fail (D.flen.getD u 0) u = 0 := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu
    have h0 := h u hu
    unfold TropicEval.flenOk at h0
    split at h0
    · next hz =>
      simp only [beq_iff_eq] at hz h0
      rw [hz, h0]; rfl
    · simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h0
      rw [h0.2, TropicEval.failIter]
      exact ih _ (by omega) (by omega)

theorem res_of (hf : ∀ u < D.V, TropicEval.flenOk D u = true)
    (h : ∀ u < D.V, TropicEval.resOk D u = true) {i : Nat} (hi : i < D.nI) :
    ∀ u < D.V, TropicEval.failIter D.fail (D.resS.getD (u * D.nI + i) 0) u =
      D.par.getD (D.resV.getD (u * D.nI + i) 0) 0 := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu
    have h0 := allBelow_spec (h u hu) i hi
    dsimp only at h0
    split at h0
    · next hz =>
      rw [beq_iff_eq.mp hz]
      exact (beq_iff_eq.mp h0).symm
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h0
      obtain ⟨⟨hne, hv⟩, hs⟩ := h0
      have hl := hf u hu
      unfold TropicEval.flenOk at hl
      rw [ite_eq_right (by simpa using hne)] at hl
      simp only [Bool.and_eq_true, Nat.ble_eq] at hl
      rw [← hs, ← hv, TropicEval.failIter]
      exact ih _ (by omega) (by omega)

theorem lookupOv_map (f : Nat → EdgeRes) (a : Nat) : ∀ (l : List Nat), a ∈ l →
    lookupOv (l.map fun a => (a, f a)) a = some (f a)
  | [], h => by simp at h
  | b :: l, h => by
    rw [List.map_cons, lookupOv]
    by_cases hb : b = a
    · simp [hb]
    · rw [ite_eq_right (by simpa using hb)]
      exact lookupOv_map f a l (by simpa [Ne.symm hb] using h)

theorem over_of (hf : ∀ u < D.V, TropicEval.flenOk D u = true)
    (hr : ∀ u < D.V, TropicEval.resOk D u = true) {u : Nat} (hu : u < D.V)
    (h : TropicEval.overOk p D u = true) : checkOverridesState (mkCert p D) u = true := by
  unfold TropicEval.overOk at h
  unfold checkOverridesState
  split
  · rfl
  · next h0 =>
    rw [ite_eq_right h0] at h
    rw [List.all_eq_true] at h ⊢
    intro a ha
    have h := h a ha
    have hne : u ≠ 0 := by simpa using h0
    have hov : lookupOv ((mkCert p D).ovMap u) a = some (toRes (D.edge u a)) := by
      show lookupOv (if u = 0 then [] else _) a = _
      rw [ite_eq_right hne]
      exact lookupOv_map (fun a => toRes (D.edge u a)) a _ ha
    unfold overrideCheckOne
    unfold TropicEval.overOne at h
    rw [hov]
    cases he : D.edge u a with
    | alive v st =>
      rw [he] at h
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨hv, hp⟩, hs⟩, hpsi⟩ := h
      have hpar : failIter (mkCert p D) st u = (mkCert p D).stPar v := by
        rw [failIter_eq]
        split at hp
        · next hin =>
          have hst : st = D.flen.getD u 0 := by
            unfold Data.edge at he
            simp only [hin] at he
            split at he
            · cases he
            · injection he with _ h2; exact h2.symm
          rw [hst, flen_of hf u hu]
          exact (beq_iff_eq.mp hp).symm
        · next hin =>
          have hin' : D.inner.getD a 0 ≠ 0 := by simpa using hin
          rw [Nat.ble_eq] at hp
          have hb : (D.inner.getD a 0 == 0) = false := by simpa using hin
          unfold Data.edge at he
          simp only [hb] at he
          split at he
          · cases he
          · injection he with h1 h2
            rw [← h1, ← h2]
            exact res_of hf hr (by omega) u hu
      simp only [toRes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨⟨by show v < D.V; omega, Or.inr ⟨hs, hpar⟩⟩, ?_⟩
      exact (edgePsi_eq (D.psiAt u) a v).trans hpsi
    | dead fid =>
      rw [he] at h
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
      obtain ⟨⟨hfid, ha'⟩, hm⟩ := h
      simp only [toRes, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by show fid < D.forb.size; omega, ?_⟩
      unfold matchesRevSuffix
      show (match ((D.forbAt fid).a :: D.grp.getD (D.forbAt fid).g []).reverse.reverse with
        | [] => true
        | last :: restRev => last == a && matchesRevPref (mkCert p D) u restRev) = true
      rw [List.reverse_reverse]
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨ha', (matchesRevPref_eq _ u).trans hm⟩

theorem forb2_of {s : Nat} (h : TropicEval.forb2Ok p D s = true) :
    checkForb2Sym (mkCert p D) s = true := by
  unfold TropicEval.forb2Ok at h
  unfold checkForb2Sym
  have h1 := walkWordC_eq p.k (expandSym (D.infoAt s).1 (D.infoAt s).2.1 (D.infoAt s).2.2)
    (S.idc p.k) .leaf
  rw [idc_eq] at h
  change walkWordC p.k _ (S.idc p.k) S.Tr.leaf = _ at h1
  simp only [mkCert, h1]
  change (if (TropicEval.walkWordC p.k (expandSym (D.infoAt s).1 (D.infoAt s).2.1 (D.infoAt s).2.2)
    (S.idc p.k) .leaf).1 then _ else _) = true at h
  split at h
  · next hc => simp [hc]
  · next hc =>
    simp only [hc, Bool.false_eq_true, ite_false]
    apply checkRangeChunked_of
    intro a ha
    have h2 := allBelow_spec h a ha
    by_cases hpm : (D.pm.getD (s * D.nA + a) 0 == 1) = true
    · rw [ite_eq_left hpm] at h2 ⊢
      simp only [walkWordC_eq, mem_eq, ← canon_eq]
      exact h2
    · rw [ite_eq_right hpm]

theorem certValid_of_checkAll (h : TropicEval.checkAll p D = true) : CertValid (mkCert p D) := by
  unfold TropicEval.checkAll at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk5, hk15⟩, hD1⟩, hq⟩, hbias⟩, hcn⟩, hV⟩, hbase⟩, halpha⟩, hd1⟩, hroot⟩, hpairs⟩,
    hforb2⟩, hgrp⟩, hforb⟩, hstates⟩, hflen⟩, hres⟩, hover⟩ := h
  have hgrp' := fun g hg => allBelow_spec hgrp g hg
  have hflen' := fun u hu => allBelow_spec hflen u hu
  exact {
    hk5 := hk5
    hk15 := hk15
    hD1 := hD1
    hq := hq
    hcn := hcn
    hA := rfl
    hV := hV
    hbase := by
      unfold TropicEval.baseOk at hbase
      unfold baseCheck
      simp only [Bool.and_eq_true] at hbase ⊢
      refine ⟨(wordCollides_eq _ _).trans hbase.1, ?_⟩
      apply checkRangeAux_of
      intro t ht
      rw [Nat.zero_add]
      exact (wordCollides_eq _ _).trans (allBelow_spec hbase.2 t ht)
    halpha := by
      intro m hm d hd t ht
      have hm' : m ≤ p.k - 3 := hm
      have hd' : d ≤ p.Dt := hd
      have h := allBelow_spec (allBelow_spec (allBelow_spec halpha m (by omega)) d (by omega)) t ht
      unfold TropicEval.alphaOk at h
      unfold alphaTripleCheck
      split
      · rfl
      · next h0 =>
        rw [ite_eq_right h0] at h
        simp only [mkCert]
        split at h
        · next hz => rw [hz]; exact (wordCollides_eq _ _).trans h
        · next a hz =>
          rw [hz]
          simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
          have h1 : a < D.nA := by omega
          simp only [h1, h.2, decide_true, Bool.and_self]
    hd1 := by
      intro a ha
      have h := allBelow_spec hd1 a ha
      unfold TropicEval.d1Ok at h
      simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
      unfold d1Check
      have h1 : 0 < D.d1.getD a 0 := by omega
      have h2 : D.d1.getD a 0 < D.V := by omega
      simp only [mkCert, h1, h2, h.1.2, h.2, decide_true, Bool.and_self]
    hcegar := fun i hi => forb_of hgrp' (allBelow_spec hforb i hi)
    hforb2 := fun s hs a ha hpm =>
      forb2_of_checkForb2Sym (forb2_of (allBelow_spec hforb2 s hs)) a ha hpm
    hstates := fun u hu => state_of hbias (allBelow_spec hstates u hu)
    hroot := by
      intro a ha
      unfold rootEdgeCheck
      have hn : lookupOv ((mkCert p D).ovMap 0) a = none := rfl
      rw [hn]
      exact (edgePsi_eq (D.psiAt 0) a _).trans (allBelow_spec hroot a ha)
    hpairs := by
      intro s hs a ha
      have h := allBelow_spec (allBelow_spec hpairs s hs) a ha
      unfold TropicEval.pairOk at h
      unfold pairDepth1Check
      rw [← edgePsi_eq] at h
      exact h
    hover := fun u hu => over_of hflen' (fun u hu => allBelow_spec hres u hu) hu (allBelow_spec hover u hu) }

/-- The bound from a successful run of the compiled checker. -/
theorem covers_length_ge_of_checkAll (h : TropicEval.checkAll p D = true)
    (hcond : ConditionsC p.k p.cn p.bn p.q) :
    ∀ w : List (Fin p.k), SuperpermutationBounds.Covers w → boundC p.k p.cn p.bn p.q ≤ w.length :=
  covers_length_ge_boundC_of_tropic (certValid_of_checkAll h) hcond

end Native
end SuperpermLowerBounds.Tropic

#print axioms SuperpermLowerBounds.Tropic.Native.covers_length_ge_of_checkAll
