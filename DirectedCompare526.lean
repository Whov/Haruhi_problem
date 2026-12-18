import DirectedWord526
import OrderBound526
import ComparisonMath526
namespace DirectedCompare526
open _root_.ChainReturns SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open DirectedPacking DirectedLedger526 DirectedWord526 ComparisonMath526

theorem norm_zero (n : ℕ) (hn : 7≤n) (ws : List Bool) :
    cellNormalization n hn ws 0=0 := by
  induction ws with
  | nil => rfl
  | cons b bs ih =>
    simp only [cellNormalization_cons,Equiv.Perm.mul_apply]
    cases b
    · simpa only [Bool.false_eq_true,if_false,show cellG n hn 0=0 from rfl] using ih
    · simpa only [if_true,Equiv.Perm.mul_apply,show cellG n hn 0=0 from rfl,
        show cellRho n hn 0=0 from rfl] using ih

theorem capOrder_le (m : ℕ) (hm : 4≤m) : capOrder m hm≤2^(3*m+2) := by
  apply OrderBound526.fixes_zero
  exact norm_zero _ _ _


private theorem ratio_eq (n : ℕ) (p t : ℚ) :
    (SuperpermutationLowerBound.ChainReturns.lam n t * n.factorial -
      SuperpermutationLowerBound.ChainReturns.intercept n p t) /
    ((n:ℚ)*SuperpermutationLowerBound.ChainReturns.lam n t-2*t) =
      raw n n.factorial p t := by
  unfold SuperpermutationLowerBound.ChainReturns.lam SuperpermutationLowerBound.ChainReturns.intercept
    raw J denom D
  congr 1 <;> ring

theorem generic_strict (m : ℕ) (hm : 5≤m) :
    DirectedPacking.branchBound (3*m+2+1)+1 ≤
      SuperpermutationLowerBound.ChainReturns.bound (3*m+2+1)
        (newP m) (newT m (capOrder m (by omega))) := by
  let n := 3*m+2
  let r := capOrder m (by omega)
  have hmQ : (5:ℚ)≤m := by exact_mod_cast hm
  have hp := new_params m r (by omega)
  have heQ : (twoThreshold m:ℚ)=2*(m:ℚ)*((m:ℚ)+1) := by simp [twoThreshold]
  have heM : (twoMax m:ℚ)=2*(m:ℚ)^2+3*m := by
    push_cast [twoMax]
    ring
  have heμ : twoMean m=(4*(m:ℚ)^2+5*m-2)/2 := by
    unfold twoMean
    rw [Nat.cast_sub (show 2≤twoThreshold m by unfold twoThreshold; nlinarith),heQ,heM]
    push_cast
    ring
  have hn' : (n:ℚ)=3*(m:ℚ)+2 := by simp [n]
  have hP : 0≤priceP m := by rw [priceP,heμ]; nlinarith
  have hP' : priceP m≤(n:ℚ)^2/4 := by
    rw [priceP,heμ,hn']
    have h := mul_nonneg (show 0≤(m:ℚ)-4 by linarith) (show 0≤(m:ℚ)+2 by positivity)
    nlinarith
  have hT : 10≤priceT m := by rw [priceT,heμ]; nlinarith
  have hT' : priceT m≤(n:ℚ)^2/2 := by rw [priceT,heμ,hn']; nlinarith
  have H := rounded_gain n r (by dsimp [n]; omega) (capOrder_le m (by omega))
    (priceP m) (priceT m) hP hP' hT hT'
  have hmdiv : (3*m+2+1)/3-1=m := by omega
  unfold DirectedPacking.branchBound
  rw [hmdiv]
  simp only [SuperpermutationLowerBound.ChainReturns.bound,Nat.add_sub_cancel,ratio_eq,newP,newT]
  change (_ + ⌈raw n n.factorial (priceP m) (priceT m)⌉₊)+1 ≤
     _ + ⌈raw n n.factorial (priceP m+1) (priceT m-1/(2*((r:ℚ)+2)))⌉₊
  omega

theorem word_beats (m : ℕ) (hm : 5≤m) (w : Almanac.Word (3*m+2+1))
    (hw : Almanac.IsSuperpermutation (3*m+2+1) w) :
    DirectedPacking.branchBound (3*m+2+1) < w.length :=
  (generic_strict m hm).trans (word_generic m (by omega) w hw)

#print axioms generic_strict
#print axioms word_beats
end DirectedCompare526
