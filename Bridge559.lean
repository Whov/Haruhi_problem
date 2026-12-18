import SlotGeometry
import Clean558

namespace SuperpermutationLowerBound.Refinement.Bridge559

theorem norm_val (n : ℕ) (hn : 7 ≤ n) (w : List Bool) (i : Fin (n+1)) :
    ((cellNormalization n hn w).symm i).val = w.foldr (Chart558.step n) i.val := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false =>
      change ((cellG n hn).symm ((cellNormalization n hn w).symm i)).val = _
      simpa only [cellG_symm_apply_val, Chart558.G, cellGInverseValue,
        List.foldr_cons, Chart558.step, Bool.false_eq_true, if_false] using
        congrArg (Chart558.G n) (ih i)
    | true =>
      change ((cellG n hn).symm ((cellRho n hn).symm
        ((cellNormalization n hn w).symm i))).val = _
      rw [cellG_symm_apply_val, cellRho_symm_apply_val, ih]
      rfl

private theorem rot_val (length cut slot j : ℕ) :
    prefixRotateIndex length cut slot j = Chart558.rot cut slot j := by
  simp only [prefixRotateIndex, Chart558.rot, Nat.add_comm slot j]

theorem index_val {v : ℕ} (off slot : ℕ) (i : Fin (v+8)) :
    (SlotDetector.index off slot i).val = Chart558.index (v+7) off slot i.val := by
  cases off with
  | zero =>
    change Chart558.Y (v+7) (prefixRotateIndex (v+8) (v+7) slot i.val) = _
    rw [rot_val]
    rfl
  | succ j =>
    change Chart558.U (v+7) (prefixRotateIndex (v+8) (v+6) j
      (prefixRotateIndex (v+8) (v+7) slot i.val)) = _
    rw [rot_val,rot_val]
    simp only [Chart558.index,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,
      show v+7-1=v+6 by omega]

theorem word_length (a : ℕ) (ha : 2 ≤ a) (w : List Bool) :
    (cellWord a w).length = ((w.map (Chart558.digitLength a))).sum := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [cellWord_cons, List.length_append, ih]
    cases b <;>
      simp [cellDigits, Chart558.digitLength] <;> omega

theorem split_get {α : Type} (w : List α) (k : ℕ) (b : α)
    (h : w[k]? = some b) : w = w.take k ++ b :: w.drop (k+1) := by
  induction w generalizing k with
  | nil => simp at h
  | cons a w ih =>
    cases k with
    | zero =>
      have hab : a = b := by simpa using h
      subst b
      rfl
    | succ k =>
      simpa only [List.take_succ_cons, List.drop_succ_cons, List.cons_append] using
        congrArg (List.cons a) (ih k (by simpa using h))

theorem actual_clean {v : ℕ} {hk : 7 ≤ v+8} {p : OverlapPath (v+8)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) (ws : List Bool)
    (hf : CellFactor (v+5) ws seg.deficitString) :
    Chart558.Clean (v+7) ws := by
  intro a c oa oc sa sc b d h₁ h₂ occ₁ occ₂ ord hhit
  have q : v+7-2=v+5 := by omega
  have r : v+7-3=v+4 := by omega
  have hor : (cellWord (v+5) (ws.take a)).length+oa <
      (cellWord (v+5) (ws.take c)).length+oc := by
    simpa only [Chart558.row,q,word_length (v+5) (by omega)] using ord
  have hh₁ : oa ≤ if b then 1 else v+4 := by simpa only [r] using occ₁.1
  have hh₂ : oc ≤ if d then 1 else v+4 := by simpa only [r] using occ₂.1
  have hs₁ : sa < if oa=0 then v+5 else v+7 := by simpa only [q] using occ₁.2
  have hs₂ : sc < if oc=0 then v+5 else v+7 := by simpa only [q] using occ₂.2
  apply SlotDetector.exclusion seg ws (ws.take a) (ws.take c) b d
      (ws.drop (a+1)) (ws.drop (c+1)) (split_get _ _ _ h₁) (split_get _ _ _ h₂)
      oa oc sa sc hh₁ hh₂ hs₁ hs₂ hor _ hf
  intro i
  apply Fin.ext
  simpa only [SlotDetector.norm, norm_val, index_val, Chart558.address] using hhit i

#print axioms actual_clean
end SuperpermutationLowerBound.Refinement.Bridge559
