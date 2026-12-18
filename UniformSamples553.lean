import UniformReturn553
namespace UniformSamples553
open UniformReturn553 SmallLedger552 Endpoints552 SuperpermutationLowerBound.ChainReturns
set_option maxRecDepth 30000
theorem n28 : lower 9 = 316181706933655474245182911776 := by
  unfold lower SmallWord552.priceP SmallWord552.priceT width endpointLoss bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem n31 : lower 10 = 8496954418957606578771817107689999 := by
  unfold lower SmallWord552.priceP SmallWord552.priceT width endpointLoss bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem n34 : lower 11 = 304179763746820030237487505075587700564 := by
  unfold lower SmallWord552.priceP SmallWord552.priceT width endpointLoss bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

/-- The older uniform cap-two fallback from CombinedLower528's residue-one branch. -/
noncomputable def fallback (m : ℕ) : ℕ :=
  let R := GeneralAlt.publicReturn m
  bound (3*m+1) (PaidMotif.priceP (2*m-1) R 2) (PaidMotif.priceT (2*m-1) R 2)

theorem old28 : prior 9 6 = 316181706933654566068878175316 ∧
    fallback 9 = 316181706933650966635743848714 := by
  unfold prior fallback PaidMotif.priceP PaidMotif.priceT PaidMotif.C PaidMotif.E width bound lam intercept
  dsimp only
  simp only [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem old31 : prior 10 20 = 8496954418957603314981584414109479 ∧
    fallback 10 = 8496954418957597003388714422689133 := by
  unfold prior fallback PaidMotif.priceP PaidMotif.priceT PaidMotif.C PaidMotif.E width bound lam intercept
  dsimp only
  simp only [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem gain28 : lower 9 = max (prior 9 6) (fallback 9) + 908176304736460 := by
  rw [n28,old28.1,old28.2]
  decide

theorem gain31 : lower 10 = max (prior 10 20) (fallback 10) + 3263790232693580520 := by
  rw [n31,old31.1,old31.2]
  decide

#print axioms n28
#print axioms n31
#print axioms gain28
#print axioms gain31
end UniformSamples553
