import TwoShort554
import TwoShortAlgebra554
import SmallWord552

namespace TwoShortWord554
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open SuperpermutationLowerBound.ChainReturns
open PaidMotif SmallLedger552 Endpoints552 TwoShortCert554
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

theorem inv_tail {H : Type*} [Group H] {D : H} {R q : ℕ} (hR : D^R=1) (hq : q≤R) :
    D^(R-q)=(D^q)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [←pow_add,Nat.sub_add_cancel hq,hR]

theorem d_eq (m : ℕ) (hm : 4≤m) :
    d (3*m) (by omega) =
      cellNormalization (3*m) (by omega) (completedPair (2*m-2) (2*m-1)) := by
  let G := cellG (3*m) (by omega)
  have hG : G^(2*m)=1 := cellG_return_residue0 m _
  have h1 : G^(2*m-1)=G⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    rw [←pow_succ,show 2*m-1+1=2*m by omega,hG]
  have h2 : G^(2*m-2)=G⁻¹^2 := by
    rw [inv_pow]
    apply eq_inv_iff_mul_eq_one.mpr
    rw [←pow_add, show 2*m-2+2=2*m by omega,hG]
  rw [completedPair_normalization _ _ _ _ (by omega) (by omega)]
  change d (3*m) (by omega) =
    cellRho (3*m) (by omega)*G^(2*m-1)*cellRho (3*m) (by omega)*G^(2*m-2)
  rw [h1,h2]
  simp only [d,a,G,mul_assoc]

theorem exclude_at (n b R k l : ℕ) (hn : 7≤n) (hb : 4≤b)
    (hk' : k+3≤R) (hl : l+2≤R)
    (hG : (cellG n hn)^(b+1)=1)
    (hPair : (cellNormalization n hn (completedPair (b-1) b))^R=1)
    (he : (d n hn)^(k+3)=a n hn*(d n hn)^l*a n hn)
    {hk : 7≤n+1} {p : OverlapPath (n+1)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (n-2) (repeatedCells (cells b (R-1)) 2) seg.deficitString := by
  obtain ⟨v,h⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at h
  subst n
  simpa only [show v+7-2=v+5 by omega] using
    TwoShort554.exclude v b R k l hb hk' hl hG hPair he seg

theorem R_class3 (j : ℕ) :
    GeneralAlt.publicReturn (7*j+3) = (9*j+4)*(12*j+5) := by
  unfold GeneralAlt.publicReturn SuperpermutationBounds.ChainReturns.returnZero
  have hz : (3*(7*j+3))%7≠0 := by omega
  have hu : SuperpermutationBounds.ChainReturns.inverseSeven (3*(7*j+3)) = 9*j+4 := by
    apply SuperpermutationBounds.ChainReturns.inverseSeven_eq_of_spec (by omega) hz (by omega)
    rw [show 7*(9*j+4)=3*(3*(7*j+3))+1 by omega]
    simp [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1<3*(7*j+3))]
  rw [if_neg hz,hu]
  rw [show 3*(7*j+3)-(9*j+4)=12*j+5 by omega]

theorem R_class4 (j : ℕ) :
    GeneralAlt.publicReturn (7*j+4) = (12*j+7)*(9*j+5) := by
  unfold GeneralAlt.publicReturn SuperpermutationBounds.ChainReturns.returnZero
  have hz : (3*(7*j+4))%7≠0 := by omega
  have hu : SuperpermutationBounds.ChainReturns.inverseSeven (3*(7*j+4)) = 12*j+7 := by
    apply SuperpermutationBounds.ChainReturns.inverseSeven_eq_of_spec (by omega) hz (by omega)
    rw [show 7*(12*j+7)=4*(3*(7*j+4))+1 by omega]
    simp [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1<3*(7*j+4))]
  rw [if_neg hz,hu]
  rw [show 3*(7*j+4)-(12*j+7)=9*j+5 by omega]

theorem cap_class3 (j : ℕ) (hj : 1≤j) :
    SmallWord552.HasCap (7*j+3) (GeneralAlt.publicReturn (7*j+3)) 2 := by
  let m := 7*j+3
  let R := GeneralAlt.publicReturn m
  let q := 3*j+2
  have hR : R=(9*j+4)*(12*j+5) := R_class3 j
  have hqR : q≤R := by dsimp [q]; rw [hR]; nlinarith
  have hq3 : 3≤q := by dsimp [q]; omega
  have H := Public530.power m (by dsimp [m]; omega) (by dsimp [m]; omega)
  have hD : (d (3*m) (by dsimp [m]; omega))^R=1 := by
    rw [d_eq m (by dsimp [m]; omega)]
    exact H
  have he := TwoShortAlgebra554.class3 (3*m) q (by dsimp [m]; omega) (by dsimp [m,q]; omega)
  intro hk p hp seg
  have hG : (cellG (3*m) (by dsimp [m]; omega))^((2*m-1)+1)=1 := by
    rw [show (2*m-1)+1=2*m by dsimp [m]; omega]
    exact cellG_return_residue0 m _
  refine exclude_at (3*m) (2*m-1) R (q-3) (R-q)
    (by dsimp [m]; omega) (by dsimp [m]; omega) (by omega) (by omega) hG H ?_ seg
  rw [show q-3+3=q by omega,inv_tail hD hqR]
  exact he

theorem cap_class4 (j : ℕ) (hj : 1≤j) :
    SmallWord552.HasCap (7*j+4) (GeneralAlt.publicReturn (7*j+4)) 2 := by
  let m := 7*j+4
  let R := GeneralAlt.publicReturn m
  let q := 3*j+1
  have hR : R=(12*j+7)*(9*j+5) := R_class4 j
  have hqR : q+3≤R := by dsimp [q]; rw [hR]; nlinarith
  have H := Public530.power m (by dsimp [m]; omega) (by dsimp [m]; omega)
  have hD : (d (3*m) (by dsimp [m]; omega))^R=1 := by
    rw [d_eq m (by dsimp [m]; omega)]
    exact H
  have he := TwoShortAlgebra554.class4 (3*m) q (by dsimp [m]; omega) (by dsimp [m,q]; omega)
  intro hk p hp seg
  have hG : (cellG (3*m) (by dsimp [m]; omega))^((2*m-1)+1)=1 := by
    rw [show (2*m-1)+1=2*m by dsimp [m]; omega]
    exact cellG_return_residue0 m _
  refine exclude_at (3*m) (2*m-1) R (R-q-3) q
    (by dsimp [m]; omega) (by dsimp [m]; omega) (by omega) (by omega) hG H ?_ seg
  rw [show R-q-3+3=R-q by omega,inv_tail hD (by omega)]
  exact he

theorem R10 : GeneralAlt.publicReturn 10=221 := by decide +kernel
theorem R11 : GeneralAlt.publicReturn 11=266 := by decide +kernel

noncomputable def boundAt (m : ℕ) : ℕ :=
  let R := GeneralAlt.publicReturn m
  bound (3*m+1) (SmallWord552.priceP (2*m-1) R 2) (SmallWord552.priceT (2*m-1) R 2)

theorem word_class3 (j : ℕ) (hj : 1≤j) :
    Almanac.LowerBoundAt (3*(7*j+3)+1) (boundAt (7*j+3)) := by
  have hR : 7≤GeneralAlt.publicReturn (7*j+3) := by rw [R_class3]; nlinarith
  have hC : (11:ℚ)≤((2*GeneralAlt.publicReturn (7*j+3)-3:ℕ):ℚ) := by exact_mod_cast (show 11≤2*GeneralAlt.publicReturn (7*j+3)-3 by omega)
  have hcost : endpointLoss 2+1≤width (GeneralAlt.publicReturn (7*j+3)) 2 := by
    unfold width endpointLoss
    linarith
  intro w hw
  exact SmallWord552.word (7*j+3) 2 (by omega) (by decide) (by omega) hcost (cap_class3 j hj) w hw

theorem word_class4 (j : ℕ) (hj : 1≤j) :
    Almanac.LowerBoundAt (3*(7*j+4)+1) (boundAt (7*j+4)) := by
  have hR : 7≤GeneralAlt.publicReturn (7*j+4) := by rw [R_class4]; nlinarith
  have hC : (11:ℚ)≤((2*GeneralAlt.publicReturn (7*j+4)-3:ℕ):ℚ) := by exact_mod_cast (show 11≤2*GeneralAlt.publicReturn (7*j+4)-3 by omega)
  have hcost : endpointLoss 2+1≤width (GeneralAlt.publicReturn (7*j+4)) 2 := by
    unfold width endpointLoss
    linarith
  intro w hw
  exact SmallWord552.word (7*j+4) 2 (by omega) (by decide) (by omega) hcost (cap_class4 j hj) w hw

theorem word31 : Almanac.LowerBoundAt 31 (boundAt 10) := word_class3 1 (by decide)
theorem word34 : Almanac.LowerBoundAt 34 (boundAt 11) := word_class4 1 (by decide)

theorem val31 : boundAt 10=8496954418957608502593620420094920 := by
  unfold boundAt SmallWord552.priceP SmallWord552.priceT width endpointLoss bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem val34 : boundAt 11=304179763746820053998995818182188039165 := by
  unfold boundAt SmallWord552.priceP SmallWord552.priceT width endpointLoss bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

def Claim : Prop := ∀ j : ℕ, 1≤j →
  Almanac.LowerBoundAt (3*(7*j+3)+1) (boundAt (7*j+3)) ∧
  Almanac.LowerBoundAt (3*(7*j+4)+1) (boundAt (7*j+4))

theorem checked : Claim := fun j hj => ⟨word_class3 j hj, word_class4 j hj⟩

theorem checked_first : Almanac.LowerBoundAt 31 8496954418957608502593620420094920 ∧
    Almanac.LowerBoundAt 34 304179763746820053998995818182188039165 :=
  ⟨val31 ▸ word31,val34 ▸ word34⟩
#print axioms checked
#print axioms checked_first
end TwoShortWord554
