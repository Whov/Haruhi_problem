import Pure538
import Transport531
namespace Transport538
open Controls509 Join471 Literal470 Ledger465 Defect464 PeriodTable464 CropTable465 Chain472 FixedHeld447 Transport511
theorem transfer {g r ry m : Nat} (hg : 4 ≤ g) (hr : 3 ≤ r)
    (hR : ReturnData g r (g*(2*g+1)) ry) (hCore : LiteralY531.ScalarHit g)
    {α : Type} (held : α) {p : List α} {raw : List Nat}
    (hp : p.length = 3*g+1) (hn : (Trace471.rows held p raw).Nodup)
    (hX : NoRepeat p raw → ¬ (repeated (gapWord g r (X g)) m ++ [0]) <:+: raw) :
    Controls g r (m+3) raw := by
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
  have bx := hX hz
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
    have h := Transport531.tight_chain_bound g r m 4 hg hr raw mixed bx by' z ds hz
    omega


#print axioms transfer
end Transport538
