import TwoSidedEntry
namespace Old551
open SuperpermutationLowerBound.ChainReturns
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem old15 : GeneralThree.secondBound 15 = 1401154860916 := by
  change bound 15 (DirectedPacking.priceP 4) (DirectedPacking.priceT 4) = _
  unfold bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem old17 : GeneralThree.secondBound 17 = 377929702570911 := by
  change bound 17 (MixedStrips.TwoSided.priceP 5 (SuperpermutationBounds.ChainReturns.returnOne 5)) (MixedStrips.TwoSided.priceT 5 (SuperpermutationBounds.ChainReturns.returnOne 5)) = _
  unfold bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem old18 : GeneralThree.secondBound 18 = 6779149503652748 := by
  change bound 18 (DirectedPacking.priceP 5) (DirectedPacking.priceT 5) = _
  unfold bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem old19 : GeneralThree.secondBound 19 = 128405663871886476 := by
  change bound 19 (PaidMotif.priceP 11 65 2) (PaidMotif.priceT 11 65 2) = _
  unfold bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem old20 : GeneralThree.secondBound 20 = 2560989430180292444 := by
  change bound 20 (MixedStrips.TwoSided.priceP 6 (SuperpermutationBounds.ChainReturns.returnOne 6)) (MixedStrips.TwoSided.priceT 6 (SuperpermutationBounds.ChainReturns.returnOne 6)) = _
  unfold bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem old21 : GeneralThree.secondBound 21 = 53646169306192127039 := by
  change bound 21 (DirectedPacking.priceP 6) (DirectedPacking.priceT 6) = _
  unfold bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem old22 : GeneralThree.secondBound 22 = 1177536880687290392924 := by
  change bound 22 (PaidMotif.priceP 13 6 2) (PaidMotif.priceT 13 6 2) = _
  unfold bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem old23 : GeneralThree.secondBound 23 = 27027341914077559219518 := by
  change bound 23 (MixedStrips.TwoSided.priceP 7 (SuperpermutationBounds.ChainReturns.returnOne 7)) (MixedStrips.TwoSided.priceT 7 (SuperpermutationBounds.ChainReturns.returnOne 7)) = _
  unfold bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem old24 : GeneralThree.secondBound 24 = 647429094760755379658767 := by
  change bound 24 (DirectedPacking.priceP 7) (DirectedPacking.priceT 7) = _
  unfold bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem old25 : GeneralThree.secondBound 25 = 16157609068778155167492001 := by
  change bound 25 (PaidMotif.priceP 15 119 2) (PaidMotif.priceT 15 119 2) = _
  unfold bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

end Old551
namespace Old551
open SuperpermutationLowerBound.ChainReturns
set_option maxRecDepth 30000
theorem old16 : GeneralThree.secondBound 16 = 22318554324833 := by
  change bound 16 (PaidMotif.priceP 9 7 7) (PaidMotif.priceT 9 7 7) = _
  unfold bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel
end Old551
