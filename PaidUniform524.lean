import PaidBranchEntry
import PaidActual523
import PaidRound524
namespace PaidUniform524
open SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns

private theorem paid_pricing (b R r : ℕ) (hR : 3≤R) (hr : 2≤r) :
    let K : ℚ := ((2*R-1:ℕ):ℚ)
    PaidMotif.priceP b R r = b+2-(K-3)*(1/(K-2/r))/2 ∧
    PaidMotif.priceT b R r = 2*(b:ℚ)-1-1/(K-2/r) := by
  dsimp only
  have h := (PaidMotif.coeffs R r hR hr).1
  have hr' : 0<(r:ℚ) := by positivity
  have e := PaidSlope524.price_to_u b ((2*R-1:ℕ):ℚ) r hr' h
  simpa only [PaidMotif.priceP,PaidMotif.E,PaidMotif.priceT,PaidMotif.C,
    show (r:ℚ)+2*((r:ℚ)-1)=3*(r:ℚ)-2 by ring] using e

private theorem public_max (m : ℕ) (hm : 9≤m) :
    GeneralAlt.publicReturn m ≤ (3*m)^2 := by
  unfold GeneralAlt.publicReturn SuperpermutationBounds.ChainReturns.returnZero
  split_ifs with h
  · have e : 2*(3*m)/7 ≤ 3*m := by omega
    exact e.trans (by nlinarith)
  · obtain ⟨_,hi,_⟩ := SuperpermutationBounds.ChainReturns.inverseSeven_spec
        (by omega : 2≤3*m) h
    exact (Nat.mul_le_mul (Nat.le_of_lt hi) (Nat.sub_le _ _)).trans (by ring_nf; omega)

private theorem regular_max (m : ℕ) (hm : 9≤m) :
    3 ≤ orderOf (cellRho (3*m) (by omega) * (cellG (3*m) (by omega))⁻¹) := by
  let n := 3*m
  let hn : 7≤n := by dsimp [n]; omega
  let B := cellRho n hn * (cellG n hn)⁻¹
  change 3≤orderOf B
  have hp : 0<orderOf B := orderOf_pos B
  by_contra! ht
  have hv : orderOf B ∣ 2 := by
    have ee : orderOf B=1 ∨ orderOf B=2 := by omega
    rcases ee with ee|ee <;> rw [ee] <;> decide
  have he := orderOf_dvd_iff_pow_eq_one.mp hv
  have hcoord := congrArg (fun f : Equiv.Perm (Fin (n+1)) => (f ⟨1, by dsimp [n]; omega⟩).val) he
  change cellRhoValue n (cellGInverseValue n (cellRhoValue n (cellGInverseValue n 1))) = 1 at hcoord
  have hval : 2≤n := by dsimp [n]; omega
  simp [cellRhoValue,cellGInverseValue,show ¬n<n by omega,show n-1<n by omega,
    show ¬n≤1 by omega,show n-1>1 by dsimp [n]; omega] at hcoord
  dsimp only [n] at hcoord
  split_ifs at hcoord <;> omega

theorem price_improves (m R r : ℕ) (hm : 9≤m) (hR : 3≤R) (hRn : R≤(3*m)^2)
    (hr : 3≤r) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+1)
      (PaidMotif.priceP (2*m-1) R r) (PaidMotif.priceT (2*m-1) R r) + 1 ≤
    SuperpermutationLowerBound.ChainReturns.bound (3*m+1)
      (PaidMotif.priceP (2*m-1) R 2) (PaidMotif.priceT (2*m-1) R 2) := by
  let n : ℕ := 3*m
  let b : ℕ := 2*m-1
  let K : ℚ := ((2*R-1:ℕ):ℚ)
  obtain ⟨hp,ht⟩ := paid_pricing b R r hR (by omega)
  obtain ⟨hp',ht'⟩ := paid_pricing b R 2 hR (by decide)
  change SuperpermutationLowerBound.ChainReturns.bound (n+1)
      (PaidMotif.priceP b R r) (PaidMotif.priceT b R r) + 1 ≤
    SuperpermutationLowerBound.ChainReturns.bound (n+1)
      (PaidMotif.priceP b R 2) (PaidMotif.priceT b R 2)
  simp only [SuperpermutationLowerBound.ChainReturns.bound, Nat.add_sub_cancel]
  change (_ + ⌈PaidSlope524.ratio n n.factorial (PaidMotif.priceP b R r)
      (PaidMotif.priceT b R r)⌉₊) + 1 ≤
    _ + ⌈PaidSlope524.ratio n n.factorial (PaidMotif.priceP b R 2)
      (PaidMotif.priceT b R 2)⌉₊
  rw [hp,ht,hp',ht',PaidSlope524.ratio_in_u,PaidSlope524.ratio_in_u]
  have hK : (5:ℚ)≤K := by dsimp [K]; exact_mod_cast (show 5≤2*R-1 by omega)
  have hKn : K≤2*(n:ℚ)^2 := by
    dsimp [K,n]; exact_mod_cast (show 2*R-1≤2*(3*m)^2 by omega)
  have hh := PaidRound524.rounding (n:ℚ) b K r n rfl (by dsimp [n]; omega)
    (by exact_mod_cast (show 7≤b by dsimp [b]; omega))
    (by exact_mod_cast (show b≤n by dsimp [b,n]; omega))
    hK hKn (by exact_mod_cast hr)
  change (_ + ⌈PaidSlope524.Q n b n.factorial K (1/(K-2/r))⌉₊) + 1 ≤
    _ + ⌈PaidSlope524.Q n b n.factorial K (1/(K-2/2))⌉₊
  omega

theorem archived_strict (m : ℕ) (hm : 9≤m) :
    PaidMotif.paidBound m (by omega) + 1 ≤
      SuperpermutationLowerBound.ChainReturns.bound (3*m+1)
        (PaidMotif.priceP (2*m-1) (GeneralAlt.publicReturn m) 2)
        (PaidMotif.priceT (2*m-1) (GeneralAlt.publicReturn m) 2) := by
  have hRad : PaidMotif.radius m = GeneralAlt.publicReturn m := by
    unfold PaidMotif.radius
    simp [show m≠4 by omega,show m≠5 by omega]
  have hCap : 3 ≤ PaidMotif.repeatCap m (by omega) := by
    unfold PaidMotif.repeatCap PaidMotif.cap
    simp only [show m≠4 by omega,show m≠5 by omega,
      show ¬(m=6 ∨ m=7 ∨ m=8) by omega,ite_false,hRad]
    rw [PaidActual523.public_motif_norm m (by omega),orderOf_inv]
    exact (regular_max m hm).trans (le_max_right _ _)
  unfold PaidMotif.paidBound
  rw [hRad]
  exact price_improves m _ _ hm
    (PaidMotif.publicRadius_ge m (by omega)) (public_max m hm) hCap

theorem word_strict (m : ℕ) (hm : 9≤m) (w : Almanac.Word (3*m+1))
    (hw : Almanac.IsSuperpermutation (3*m+1) w) :
    PaidMotif.paidBound m (by omega) < w.length :=
  (archived_strict m hm).trans (PaidActual523.general_lower m (by omega) w hw)
#print axioms archived_strict
#print axioms word_strict
#print axioms price_improves
end PaidUniform524
