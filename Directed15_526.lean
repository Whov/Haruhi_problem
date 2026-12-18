import DirectedWord526
import SlotGeometry
namespace Directed15_526
open _root_.ChainReturns SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.SlotDetector DirectedLedger526 DirectedWord526

set_option maxRecDepth 180000
set_option maxHeartbeats 30000000
theorem exact_cap : HasCap 4 6 := by
  intro hk p hp seg
  let ws := aWord 4 6
  let x := ws.take 11
  let y := ws.take 436
  have hx : ws=x++false::ws.drop 12 := by decide +kernel
  have hy : ws=y++false::ws.drop 437 := by decide +kernel
  have hord : (cellWord 12 x).length+0 < (cellWord 12 y).length+0 := by decide +kernel
  have hh : ∀ i : Fin 15, (norm (v:=7) x).symm (index 0 0 i) =
      (norm (v:=7) y).symm (index 0 10 i) := by decide +kernel
  exact exclusion seg ws x y false false (ws.drop 12) (ws.drop 437) hx hy
    0 0 0 10 (by decide) (by decide) (by decide) (by decide) hord hh

theorem word15 (w : Almanac.Word 15) (hw : Almanac.IsSuperpermutation 15 w) :
    1401154861037 ≤ w.length := by
  have H := word_with_cap 4 6 (by decide) (by decide) exact_cap w hw
  have E : SuperpermutationLowerBound.ChainReturns.bound 15 (newP 4) (newT 4 6) =
      1401154861037 := by
    unfold newP newT DirectedPacking.priceP DirectedPacking.priceT
      SuperpermutationLowerBound.ChainReturns.bound SuperpermutationLowerBound.ChainReturns.lam
      SuperpermutationLowerBound.ChainReturns.intercept
    dsimp only
    rw [← Int.ceil_toNat,Rat.ceil_def']
    decide +kernel
  rwa [E] at H
theorem old15 : DirectedPacking.branchBound 15 = 1401154860916 := by
  unfold DirectedPacking.branchBound DirectedPacking.priceP DirectedPacking.priceT
    SuperpermutationLowerBound.ChainReturns.bound SuperpermutationLowerBound.ChainReturns.lam
    SuperpermutationLowerBound.ChainReturns.intercept
  dsimp only
  rw [← Int.ceil_toNat,Rat.ceil_def']
  decide +kernel
#print axioms old15
#print axioms exact_cap
#print axioms word15
end Directed15_526
