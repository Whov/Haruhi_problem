import Controls509

namespace Transport511
open Controls509 Join471 Literal470 Ledger465 Defect464 PeriodTable464 CropTable465 Chain472 FixedHeld447

structure ReturnData (g r rx ry : Nat) : Prop where
  main : walk (List.range (3*g+1)) (repeated (E g) r) = List.range (3*g+1)
  xy : walk (List.range (3*g+1)) (CropTable465.crop g r) = (List.range (3*g+1)).rotate (3*g-3)
  plY : walk (List.range (3*g+1)) (yc g r) = (List.range (3*g+1)).rotate (3*g-1)
  plX : (walk (List.range (3*g+1)) (suffixWord (3*g) ++ X g ++ repeated (E g) (r-1))).rotate 2 =
    List.range (3*g+1)
  homoX : walk (List.range (3*g+1)) (repeated (gapWord g r (X g)) rx) = List.range (3*g+1)
  homoY : walk (List.range (3*g+1)) (repeated (gapWord g r (Y g)) ry) = List.range (3*g+1)

theorem head_rep {w : List Nat} {k u : Nat} (hk : 0 < k) (h : w.head? = some u) :
    (repeated w k).head? = some u := by
  cases k with
  | zero => omega
  | succ k =>
    rw [repeated_succ]
    cases w <;> simp_all

theorem head_E {g : Nat} (hg : 4 ≤ g) : (E g).head? = some 0 := by
  have hf : 3 ≤ g*(2*g+1) := le_trans (by omega : 3 ≤ g) (Nat.le_mul_of_pos_right _ (by omega))
  unfold E A
  rw [show g*(2*g+1)-2 = (g*(2*g+1)-3)+1 by omega,repeated_succ]
  unfold longWord
  rw [show 3*g-2 = (3*g-3)+1 by omega,List.replicate_succ]
  rfl

theorem head_gap {g r : Nat} (hg : 4 ≤ g) (hr : 3 ≤ r) (w : List Nat) :
    (gapWord g r w).head? = some 0 := by
  have h := head_rep (by omega : 0 < r-2) (head_E hg)
  unfold gapWord
  generalize hrw : repeated (E g) (r-2) = l at h ⊢
  cases l <;> simp_all

theorem transfer {g r rx ry : Nat} (hg : 4 ≤ g) (hr : 3 ≤ r)
    (hx : 0 < rx) (hy : 0 < ry) (hR : ReturnData g r rx ry)
    {α : Type} (held : α) {p : List α} {raw : List Nat}
    (hp : p.length = 3*g+1) (hn : (Trace471.rows held p raw).Nodup) :
    Controls g r (rx+ry) raw := by
  have hz := Trace471.noRepeat_of_trace held p raw hn
  have pure (e : Nat) (he : e≤2) : ¬ (repeated (E g) r ++ [e]) <:+: raw := by
    exact reject hp hz (i:=0) (j:=0) (head_rep (by omega) (head_E hg)) (by omega) (by omega) (by simpa using hR.main.symm)
  have mixed : MixedForbidden g r raw := by
    intro hi
    have hm : ¬ (CropTable465.crop g r ++ [0]) <:+: raw := by
      apply reject hp hz (u := 2) (i := 3*g-3) (j := 0)
      · rfl
      · omega
      · omega
      · simpa using hR.xy.symm
    exact hm ((mixed_infix g r 0 hg).trans hi)
  have bx : ¬ (repeated (gapWord g r (X g)) rx ++ [0]) <:+: raw := by
    exact reject hp hz (i:=0) (j:=0) (head_rep hx (head_gap hg hr _)) (by omega) (by omega) (by simpa using hR.homoX.symm)
  have by' : ¬ (repeated (gapWord g r (Y g)) ry ++ [0]) <:+: raw := by
    exact reject hp hz (i:=0) (j:=0) (head_rep hy (head_gap hg hr _)) (by omega) (by omega) (by simpa using hR.homoY.symm)
  refine ⟨pure,?_,?_,chain_bound g r rx ry hg hr raw mixed bx by'⟩
  · intro hi
    have hY : ¬ (yc g r ++ [2]) <:+: raw := by
      apply reject hp hz (u := 0) (i := 3*g-1) (j := 0)
      · rfl
      · omega
      · omega
      · simpa using hR.plY.symm
    exact hY ((leftY_infix g r hg (by omega)).trans hi)
  · intro prev hi
    have hX : ¬ ((suffixWord (3*g) ++ X g ++ repeated (E g) (r-1)) ++ [0]) <:+: raw := by
      apply reject hp hz (u := 2) (i := 0) (j := 2)
      · rfl
      · omega
      · omega
      · simpa using hR.plX.symm
    exact hX ((longX_context g r 0 hg prev).trans hi)

#print axioms transfer
end Transport511
