import Transport538
import HeadYCount544
namespace TransportOdd544
open Controls509 Join471 Literal470 Ledger465 Defect464 PeriodTable464 CropTable465 Chain472 FixedHeld447 Transport511
theorem transfer {g r ry m : Nat} (hg : 4 ≤ g) (hr : 3 ≤ r)
    (hR : ReturnData g r (g*(2*g+1)) ry) (hCore : LiteralY531.ScalarHit g)
    {α : Type} (held : α) {p : List α} {raw : List Nat}
    (hp : p.length=3*g+1) (hn : (Trace471.rows held p raw).Nodup)
    (hX : NoRepeat p raw → ¬ (repeated (gapWord g r (X g)) m ++ [0]) <:+: raw) :
    Controls g r (m+2) raw := by
  have hz := Trace471.noRepeat_of_trace held p raw hn
  have base := Transport538.transfer hg hr hR hCore held hp hn hX
  have mixed : MixedForbidden g r raw := by
    intro hi
    have hm : ¬ (CropTable465.crop g r ++ [0]) <:+: raw := by
      apply reject hp hz (u := 2) (i := 3*g-3) (j := 0)
      · rfl
      · omega
      · omega
      · simpa using hR.xy.symm
    exact hm ((mixed_infix g r 0 hg).trans hi)
  exact ⟨base.pure,base.noY,base.noX,
    HeadYCount544.tight_ordered g r m hg hr raw mixed (hX hz)
      (Headed543.no_headedY g r hg (by omega) hCore hR.main hp hz)⟩
#print axioms transfer
end TransportOdd544
