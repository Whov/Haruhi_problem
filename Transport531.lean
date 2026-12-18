import ActualY531
import Return514
namespace Transport531
open Controls509 Join471 Literal470 Ledger465 Defect464 PeriodTable464 CropTable465 Chain472 FixedHeld447 Transport511
theorem tight_ordered_run_bound (xs : List Defect) (rx ry : ℕ) (h : ordered xs)
    (hx : ¬ List.replicate rx .X <:+: xs) (hy : ¬ List.replicate ry .Y <:+: xs) :
    xs.length + 2 ≤ rx+ry := by
  obtain ⟨y,x,hs⟩ := monotone_blocks xs h
  have hxx : x < rx := by
    by_contra! hn
    apply hx
    refine ⟨List.replicate y .Y, List.replicate (x-rx) .X, ?_⟩
    rw [List.append_assoc,← List.replicate_add,show rx+(x-rx)=x by omega,←hs]
  have hyy : y < ry := by
    by_contra! hn
    apply hy
    refine ⟨[], List.replicate (y-ry) .Y ++ List.replicate x .X, ?_⟩
    rw [List.nil_append,←List.append_assoc,←List.replicate_add,show ry+(y-ry)=y by omega,←hs]
  simp [hs]
  omega

theorem tight_chain_bound (g r rx ry : Nat) (hg : 4 ≤ g) (hr : 3 ≤ r)
    (raw : List Nat) (hm : MixedForbidden g r raw)
    (hx : ¬ (repeated (gapWord g r (rawDefect g .X)) rx ++ [0]) <:+: raw)
    (hy : ¬ (repeated (gapWord g r (rawDefect g .Y)) ry ++ [0]) <:+: raw)
    (z : Defect) (ds : List Defect)
    (hc : (rawDefect g z ++ encode g r ds ++ [0]) <:+: raw) :
    ds.length + 1 < rx+ry := by
  have ho := ordered_tail (ordered_of_factor g r hg hr raw hm z ds hc)
  have hi : (encode g r ds ++ [0]) <:+: raw :=
    (show (encode g r ds ++ [0]) <:+: (rawDefect g z ++ encode g r ds ++ [0]) from
      ⟨rawDefect g z,[],by simp [List.append_assoc]⟩).trans hc
  have hh : ds.length + 2 ≤ rx+ry := by
    apply tight_ordered_run_bound ds rx ry ho
    · intro h
      exact hx ((hom_infix g r rx hg hr .X ds h).trans hi)
    · intro h
      exact hy ((hom_infix g r ry hg hr .Y ds h).trans hi)

  omega

theorem transfer {g r rx ry : Nat} (hg : 4 ≤ g) (hr : 3 ≤ r)
    (hx : 0 < rx) (hR : ReturnData g r rx ry) (hCore : LiteralY531.ScalarHit g)
    {α : Type} (held : α) {p : List α} {raw : List Nat}
    (hp : p.length = 3*g+1) (hn : (Trace471.rows held p raw).Nodup) :
    Controls g r (rx+3) raw := by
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
  have by' : ¬ (repeated (gapWord g r (Y g)) 4 ++ [0]) <:+: raw :=
    ActualY531.no_fourY g r hg (by omega)
      hCore hR.main hp hz
  refine ⟨pure,?_,?_,?_⟩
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
  · intro z ds hz
    have h := tight_chain_bound g r rx 4 hg hr raw mixed bx by' z ds hz
    omega

theorem trace_controls (g : Nat) (hg : 6≤g) (hCore : LiteralY531.ScalarHit g)
    {α : Type} (held : α) {p : List α} {raw : List Nat}
    (hp : p.length=3*g+1) (hn : (Join471.Trace471.rows held p raw).Nodup) :
    Controls509.Controls g (ActualPeriod511.period g) (g*(2*g+1)+3) raw := by
  have hr := Return514.larger_than_ten g hg
  have hx : 0 < g*(2*g+1) := Nat.mul_pos (by omega) (by omega)
  exact transfer (by omega) (by omega) hx (Return514.returnData g hg) hCore held hp hn

#print axioms transfer
#print axioms trace_controls
end Transport531
