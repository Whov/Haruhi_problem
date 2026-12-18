import DirectedWord526
import Returns525
namespace DirectedReturn526
open _root_.ChainReturns SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open DirectedLedger526 DirectedWord526

theorem power_val {n : ℕ} (f : Equiv.Perm (Fin n)) (g : ℕ→ℕ)
    (hg : ∀ i : Fin n, (f i).val=g i.val) (r : ℕ) (i : Fin n) :
    ((f^r) i).val=Returns525.iter g r i.val := by
  induction r generalizing i with
  | zero => simp [Returns525.iter]
  | succ r ih => rw [pow_succ,Equiv.Perm.mul_apply,ih,hg]; rfl

theorem power_reduce {G : Type*} [Group G] (f : G) {p k : ℕ}
    (h : f^p=1) (hk : k≤p) : f^(p-k)=(f⁻¹)^k := by
  rw [inv_pow]
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← pow_add,Nat.sub_add_cancel hk,h]

theorem return_coord (m : ℕ) (hm : 4≤m) (i : Fin (3*m+2+1)) :
    (cellNormalization (3*m+2) (by omega)
      (completedPair (twoMax m-1) (twoThreshold m-2)) i).val=Returns525.A m i.val := by
  let n := 3*m+2
  let R := (m+1)*(2*m+1)
  let G := cellG n (by dsimp [n]; omega)
  let rho := cellRho n (by dsimp [n]; omega)
  have e : G^R=1 := cellG_return_residue2 m (by omega)
  have hR : R=twoThreshold m+m+1 := by dsimp [R,twoThreshold]; ring
  have hM : twoMax m=twoThreshold m+m := by unfold twoMax twoThreshold; ring
  have hQ : 4≤twoThreshold m := by
    have hp := Nat.mul_le_mul_left (2*m) (show 1≤m+1 by omega)
    simp only [Nat.mul_one] at hp
    unfold twoThreshold
    omega
  have eA : twoMax m-1=R-2 := by omega
  have eB : twoThreshold m-2=R-(m+3) := by omega
  rw [completedPair_normalization _ _ _ _ (by omega) (by omega)]
  change ((rho*G^(twoThreshold m-2)*rho*G^(twoMax m-1)) i).val = _
  rw [eA,eB,power_reduce G e (by omega),power_reduce G e (by omega)]
  simp only [Equiv.Perm.mul_apply]
  have gi (j : Fin (n+1)) : ((G⁻¹) j).val=Returns525.gi n j.val := rfl
  rw [show (rho (((G⁻¹)^(m+3)) (rho (((G⁻¹)^2) i)))).val =
      Returns525.rho n ((((G⁻¹)^(m+3)) (rho (((G⁻¹)^2) i))).val) from rfl]
  rw [power_val _ _ gi]
  rw [show (rho (((G⁻¹)^2) i)).val = Returns525.rho n ((((G⁻¹)^2) i).val) from rfl]
  rw [power_val _ _ gi]
  rfl

theorem checked_cap (m r : ℕ) (hm : 4≤m) (hr : 1≤r) (hret : Returns525.returns m r) :
    HasCap m r := by
  intro hk p hp seg
  apply actual_identity_cell_avoidance (3*m+2) (by omega) p hp seg
  · exact repeatedCells_ne_nil (by simp [completedPair,completedChain]) (by omega)
  · unfold aWord
    rw [repeatedCells_normalization]
    apply Equiv.ext
    intro i
    apply Fin.ext
    rw [power_val _ _ (return_coord m hm)]
    exact hret i

theorem cap18 : HasCap 5 24 := checked_cap 5 24 (by decide) (by decide) Returns525.cap18
theorem cap21 : HasCap 6 18 := checked_cap 6 18 (by decide) (by decide) Returns525.cap21
theorem cap24 : HasCap 7 68 := checked_cap 7 68 (by decide) (by decide) Returns525.cap24

theorem word18 (w : Almanac.Word 18) (hw : Almanac.IsSuperpermutation 18 w) :
    6779149503681535 ≤ w.length := by
  have H := word_with_cap 5 24 (by decide) (by decide) cap18 w hw
  have E : SuperpermutationLowerBound.ChainReturns.bound 18 (newP 5) (newT 5 24) =
      6779149503681535 := by
    unfold newP newT DirectedPacking.priceP DirectedPacking.priceT
      SuperpermutationLowerBound.ChainReturns.bound SuperpermutationLowerBound.ChainReturns.lam
      SuperpermutationLowerBound.ChainReturns.intercept
    dsimp only
    rw [← Int.ceil_toNat,Rat.ceil_def']
    decide +kernel
  rwa [E] at H

theorem word21 (w : Almanac.Word 21) (hw : Almanac.IsSuperpermutation 21 w) :
    53646169306257139650 ≤ w.length := by
  have H := word_with_cap 6 18 (by decide) (by decide) cap21 w hw
  have E : SuperpermutationLowerBound.ChainReturns.bound 21 (newP 6) (newT 6 18) =
      53646169306257139650 := by
    unfold newP newT DirectedPacking.priceP DirectedPacking.priceT
      SuperpermutationLowerBound.ChainReturns.bound SuperpermutationLowerBound.ChainReturns.lam
      SuperpermutationLowerBound.ChainReturns.intercept
    dsimp only
    rw [← Int.ceil_toNat,Rat.ceil_def']
    decide +kernel
  rwa [E] at H
theorem old18 : DirectedPacking.branchBound 18 = 6779149503652748 := by
  unfold DirectedPacking.branchBound DirectedPacking.priceP DirectedPacking.priceT
    SuperpermutationLowerBound.ChainReturns.bound SuperpermutationLowerBound.ChainReturns.lam
    SuperpermutationLowerBound.ChainReturns.intercept
  dsimp only
  rw [← Int.ceil_toNat,Rat.ceil_def']
  decide +kernel
#print axioms old18
theorem old21 : DirectedPacking.branchBound 21 = 53646169306192127039 := by
  unfold DirectedPacking.branchBound DirectedPacking.priceP DirectedPacking.priceT
    SuperpermutationLowerBound.ChainReturns.bound SuperpermutationLowerBound.ChainReturns.lam
    SuperpermutationLowerBound.ChainReturns.intercept
  dsimp only
  rw [← Int.ceil_toNat,Rat.ceil_def']
  decide +kernel
#print axioms old21
#print axioms word18
#print axioms word21
end DirectedReturn526
