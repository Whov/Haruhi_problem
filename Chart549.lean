import Twist549
import Flank530

namespace Chart549
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open PaidMotif
open Twist549
set_option maxHeartbeats 1500000

theorem relabel_range (n i : ℕ) (hn : 3≤n) (hi : i≤n) : relabel i≤n := by
  unfold relabel
  split_ifs <;> omega

theorem pow_chart (n : ℕ) (hn : 7≤n) (P : ℕ)
    (O : Equiv.Perm (Fin (n+1)))
    (hO : ∀ i, relabel (O i).val=twist n (relabel i.val))
    (i : Fin (n+1)) : relabel ((O^P) i).val= run (twist n) P (relabel i.val) := by
  induction P with
  | zero => rfl
  | succ P ih =>
    rw [pow_succ', Equiv.Perm.mul_apply,hO,run,ih]

theorem model_period (m : ℕ) (hm : 6≤m) :
    let G := cellG (3*m) (by omega)
    let r := cellRho (3*m) (by omega)
    ((G^2*r⁻¹)*(G*r⁻¹)^2)^(2*m)=1 := by
  intro G r
  apply Equiv.ext
  intro i
  apply Fin.ext
  apply relabel_injective
  rw [pow_chart _ (by omega) _ _ _ i]
  · exact twist_period m (relabel i.val) (by omega) (relabel_range _ _ (by omega) (by omega))
  · intro j
    have h : j.val≤3*m := by omega
    change relabel (original (3*m) j.val) = twist (3*m) (relabel j.val)
    exact coordinate _ _ (by omega) h

theorem shorter_chart {m R : ℕ} (hm : 6≤m) (hR : 3≤R)
    (hp : (cellNormalization (3*m) (by omega) (completedPair (2*m-2) (2*m-1)))^R=1) :
    (cellNormalization (3*m) (by omega) (cells (2*m-1) (R-1)))^(2*m)=1 := by
  let n := 3*m
  let hn : 7≤n := by dsimp [n]; omega
  let N := cellNormalization n hn
  let G := cellG n hn
  let ρ := cellRho n hn
  let A := ρ*G⁻¹^2
  let B := ρ*G⁻¹
  let pair := completedPair (2*m-2) (2*m-1)
  have hperiod : G^(2*m)=1 := cellG_return_residue0 m hn
  have reduce (k : ℕ) (hk : k≤2*m) : G^(2*m-k)=(G⁻¹)^k := by
    rw [inv_pow]
    apply eq_inv_iff_mul_eq_one.mpr
    rw [←pow_add,Nat.sub_add_cancel hk,hperiod]
  have hA : N (completedChain (2*m-2))=A := by
    rw [show N (completedChain (2*m-2))=ρ*G^(2*m-2)
      from completedChain_normalization _ _ _ (by omega),reduce 2 (by omega)]
  have hB : N (completedChain (2*m-1))=B := by
    rw [show N (completedChain (2*m-1))=ρ*G^(2*m-1)
      from completedChain_normalization _ _ _ (by omega),reduce 1 (by omega),pow_one]
  have hpair : N pair=B*A := by
    change N (completedChain (2*m-2) ++ completedChain (2*m-1))=_
    rw [show N (_++_)=N (completedChain (2*m-1))*N (completedChain (2*m-2))
       from cellNormalization_append _ _ _ _,hA,hB]
  have hpow : (B*A)^R=1 := hpair ▸ hp
  have hPow : (B*A)^(R-2) = ((B*A)⁻¹)^2 := by
    rw [inv_pow]
    apply eq_inv_iff_mul_eq_one.mpr
    rw [←pow_add,Nat.sub_add_cancel (by omega : 2≤R),hpow]
  have he : N (cells (2*m-1) (R-1)) = B⁻¹ * (A⁻¹ * B⁻¹) := by
    have H := Flank530.cells_pair (2*m-1) (R-2)
    rw [show R-2+1=R-1 by omega,show 2*m-1-1=2*m-2 by omega] at H
    rw [H, show N (_++_)= N (completedChain (2*m-2)) *
          N (repeatedCells pair (R-2)) from cellNormalization_append _ _ _ _,
      hA, show N (repeatedCells pair (R-2))=(N pair)^(R-2) from repeatedCells_normalization _ _ _ _,
      hpair,hPow]
    rw [pow_two]
    group
  have hmodel : (A⁻¹*B⁻¹^2)^(2*m)=1 := by
    have hA' : A⁻¹=G^2*ρ⁻¹ := by dsimp [A]; group
    have hB' : B⁻¹=G*ρ⁻¹ := by dsimp [B]; group
    rw [hA',hB']
    exact model_period m hm
  change (N (cells (2*m-1) (R-1)))^(2*m)=1
  rw [he]
  have hc : B⁻¹*(A⁻¹*B⁻¹)=(MulAut.conj B⁻¹) (A⁻¹*B⁻¹^2) := by
    rw [MulAut.conj_apply]
    group
  rw [hc,←map_pow,hmodel,map_one]

#print axioms model_period
#print axioms shorter_chart
end Chart549
