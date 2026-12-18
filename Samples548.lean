import DirectedReturn526
import DirectedWord548
import Directed15_526
namespace Samples548
open SuperpermutationLowerBound ChainReturns DirectedLedger526 DirectedLedger548 DirectedWord548
set_option maxRecDepth 25000
theorem word15 (w : Almanac.Word 15) (hw : Almanac.IsSuperpermutation 15 w) :
   1401154861078 ≤ w.length := by
  have h := gated_with_cap 4 6 (by decide) (by decide) Directed15_526.exact_cap w hw
  have hv : SuperpermutationLowerBound.ChainReturns.bound 15 (gatedP 4 6) (gatedT 4 6) =
      1401154861078 := by
    unfold gatedP newP gatedT TightLedger547.stride DirectedPacking.priceP DirectedPacking.priceT
      SuperpermutationLowerBound.ChainReturns.bound SuperpermutationLowerBound.ChainReturns.lam
      SuperpermutationLowerBound.ChainReturns.intercept
    dsimp only
    rw [← Int.ceil_toNat,Rat.ceil_def']
    decide +kernel
  rwa [hv] at h

theorem word18 (w : Almanac.Word 18) (hw : Almanac.IsSuperpermutation 18 w) :
   6779149503715131 ≤ w.length := by
  have h := gated_with_cap 5 24 (by decide) (by decide) DirectedReturn526.cap18 w hw
  have hv : SuperpermutationLowerBound.ChainReturns.bound 18 (gatedP 5 24) (gatedT 5 24) =
      6779149503715131 := by
    unfold gatedP newP gatedT TightLedger547.stride DirectedPacking.priceP DirectedPacking.priceT
      SuperpermutationLowerBound.ChainReturns.bound SuperpermutationLowerBound.ChainReturns.lam
      SuperpermutationLowerBound.ChainReturns.intercept
    dsimp only
    rw [← Int.ceil_toNat,Rat.ceil_def']
    decide +kernel
  rwa [hv] at h

theorem word21 (w : Almanac.Word 21) (hw : Almanac.IsSuperpermutation 21 w) :
   53646169306336625348 ≤ w.length := by
  have h := gated_with_cap 6 18 (by decide) (by decide) DirectedReturn526.cap21 w hw
  have hv : SuperpermutationLowerBound.ChainReturns.bound 21 (gatedP 6 18) (gatedT 6 18) =
      53646169306336625348 := by
    unfold gatedP newP gatedT TightLedger547.stride DirectedPacking.priceP DirectedPacking.priceT
      SuperpermutationLowerBound.ChainReturns.bound SuperpermutationLowerBound.ChainReturns.lam
      SuperpermutationLowerBound.ChainReturns.intercept
    dsimp only
    rw [← Int.ceil_toNat,Rat.ceil_def']
    decide +kernel
  rwa [hv] at h

theorem word24 (w : Almanac.Word 24) (hw : Almanac.IsSuperpermutation 24 w) :
   647429094760881934303471 ≤ w.length := by
  have h := gated_with_cap 7 68 (by decide) (by decide) DirectedReturn526.cap24 w hw
  have hv : SuperpermutationLowerBound.ChainReturns.bound 24 (gatedP 7 68) (gatedT 7 68) =
      647429094760881934303471 := by
    unfold gatedP newP gatedT TightLedger547.stride DirectedPacking.priceP DirectedPacking.priceT
      SuperpermutationLowerBound.ChainReturns.bound SuperpermutationLowerBound.ChainReturns.lam
      SuperpermutationLowerBound.ChainReturns.intercept
    dsimp only
    rw [← Int.ceil_toNat,Rat.ceil_def']
    decide +kernel
  rwa [hv] at h
#print axioms word15
#print axioms word18
#print axioms word21
#print axioms word24
end Samples548
