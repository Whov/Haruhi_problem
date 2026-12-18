import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace Endpoint466

-- The spacing endpoints and the lost windows use a shared budget.
theorem endpoint_budget (A R k len s u O d N z ends : ℤ)
    (hA : 1 ≤ A) (hR : 7 ≤ R) (hO : 0 ≤ O) (hz : 0 ≤ z)
    (hu : u ≤ 3*O+z) (hs : len+s ≤ R*k+u)
    (hk : k ≤ A*(s+u)+A-1) (hd : k+O+1 ≤ d)
    (he : ends ≤ 2*R-R*z) (hN : N ≤ len+ends+1) :
    A*N ≤ (A*R-1)*d+A*(R+2) := by
  have ha : 0 ≤ A := by omega
  have ha1 : 0 ≤ A-1 := by omega
  have h7 : 0 ≤ R-7 := by omega
  have hAR : 0 ≤ A*R-1 := by nlinarith [mul_nonneg ha h7]
  have hO' : 0 ≤ A*R-1-6*A := by nlinarith [mul_nonneg ha h7]
  have hz' : 0 ≤ A*R-2*A := by nlinarith [mul_nonneg ha h7]
  have hs' := mul_le_mul_of_nonneg_left hs ha
  have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*A by omega)
  have hd' := mul_le_mul_of_nonneg_left hd hAR
  have hN' := mul_le_mul_of_nonneg_left hN ha
  have he' := mul_le_mul_of_nonneg_left he ha
  nlinarith [mul_nonneg hO' hO,mul_nonneg hz' hz]

-- Relaxed endpoint version: allow two uncertified intervals independently
-- of the lengths of the pure maximal prefix and suffix.
theorem independent_budget (A R k len s u O d N ends : ℤ)
    (hA : 1 ≤ A) (hR : 7 ≤ R) (hO : 0 ≤ O)
    (hu : u ≤ 3*O+2) (hs : len+s ≤ R*k+u)
    (hk : k ≤ A*(s+u)+A-1) (hd : k+O+1 ≤ d)
    (he : ends ≤ 2*R+1) (hN : N ≤ len+ends+1) :
    A*N ≤ (A*R-1)*d+A*(R+7) := by
  have ha : 0 ≤ A := by omega
  have h7 : 0 ≤ R-7 := by omega
  have hAR : 0 ≤ A*R-1 := by nlinarith [mul_nonneg ha h7]
  have hO' : 0 ≤ A*R-1-6*A := by nlinarith [mul_nonneg ha h7]
  have hs' := mul_le_mul_of_nonneg_left hs ha
  have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*A by omega)
  have hd' := mul_le_mul_of_nonneg_left hd hAR
  have hN' := mul_le_mul_of_nonneg_left hN ha
  have he' := mul_le_mul_of_nonneg_left he ha
  nlinarith [mul_nonneg hO' hO]

-- The no-defect case stands on the maximal pair period alone.
theorem no_defects (A R N : ℤ) (hA : 0 ≤ A) (hN : N ≤ R+1) :
    A*N ≤ A*(R+2) := by
  exact mul_le_mul_of_nonneg_left (by omega) hA

-- G = actual gap count (K+1); a possible terminal unpaired large gap
-- is not counted in N. B is the independent boundary surplus.
set_option maxHeartbeats 800000 in
theorem transfer (A T H N d L K B F c q : ℤ)
    (hA : 1 ≤ A) (hT : 1 ≤ T) (hc : 0 ≤ c)
    (hG : K+1 ≤ 2*N+1)
    (hden : 2*q*T = c*(H*T-A))
    (hN : A*N ≤ T*d+B)
    (hgap : 2*(L+K+1) ≤ H*(K+1)+F-2*d) :
    T*(2*c*(L+K)-2*q*K) ≤ 2*c*B+2*q*T+c*A+c*T*F-2*c*T := by
  have ht : 0 ≤ T := by omega
  have hG' := mul_le_mul_of_nonneg_left hG (show 0 ≤ c*A by positivity)
  have hN' := mul_le_mul_of_nonneg_left hN (show 0 ≤ 2*c by omega)
  have hgap' := mul_le_mul_of_nonneg_left hgap (show 0 ≤ c*T by positivity)
  have hden' := congrArg (fun x : ℤ => x*(K+1)) hden
  change (2*q*T)*(K+1) = (c*(H*T-A))*(K+1) at hden'
  nlinarith only [hG',hN',hgap',hden']

-- Inputs to transfer: A=m+1, T=A*R-1, B=A*(R+7),
-- F=P-g+2, c=2*T, q=H*T-A. Each subtotal includes the
-- extra 2*c witness cushion and either class of departing toll.
def total (g A R : ℤ) (overfull : Bool) : ℤ :=
  let P := g*(2*g+1)
  let H := P+g-2
  let T := A*R-1
  let B := A*(R+7)
  let F := P-g+2
  let c := 2*T
  let q := H*T-A
  let toll := if overfull then 7*c-q*(3*g-7) else 2*c-4*q
  2*c*B+2*q*T+c*A+c*T*F-2*c*T+T*(2*c+toll)

theorem restart14 : 0 < total 4 57 14 false ∧ total 4 57 14 true < 0 :=
  by decide +kernel
theorem restart17 : total 5 79 29 false < 0 ∧ total 5 79 29 true < 0 :=
  by decide +kernel
theorem restart20 : total 6 105 18 false < 0 ∧ total 6 105 18 true < 0 :=
  by decide +kernel

#print axioms independent_budget
#print axioms restart14
#print axioms restart17
#print axioms restart20
#print axioms endpoint_budget
#print axioms no_defects
#print axioms transfer
end Endpoint466
