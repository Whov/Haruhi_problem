import Endpoint466
import Mathlib.Tactic

namespace Tariff509

-- If the local geometry supplies a spacing cap R and run cap A-1,
-- these tariff and endpoint inequalities require no finite search in n.
theorem symbolic (g A R : ℤ) (hg : 5 ≤ g) (hA : 1 ≤ A) (hR : 10 ≤ R)
    (hpay : 2 ≤ A*(R-9)) :
    let n := 3*g+2
    let T := A*R-1
    let H := 2*g*g+2*g-2
    let F := 2*g*g+2
    let q := H*T-A
    let c := 2*T
    let B := A*(R+8)
    let run := 4*B+2*q+2*A+2*T*F
    let extra := 2*c+2*q
    0 < T ∧ 0 < q ∧
    run + (2*c-4*q) ≤ 0 ∧
    run + (7*c-q*(n-7)) ≤ 0 ∧
    extra+run+6*q*(n-2)+2*q*(n-4) ≤ q*(8*n-14) := by
  dsimp only
  have hT : 0 < A*R-1 := by nlinarith [mul_nonneg (show 0 ≤ A-1 by omega) (show 0 ≤ R-1 by omega)]
  have hTA : A ≤ A*R-1 := by nlinarith [mul_nonneg (show 0 ≤ A-1 by omega) (show 0 ≤ R-2 by omega)]
  have hgT : 0 ≤ (g-5)*(A*R-1) := mul_nonneg (by omega) (by omega)
  have hH : 58 ≤ 2*g*g+2*g-2 := by nlinarith [sq_nonneg (g-5)]
  have hq : 57*(A*R-1) ≤ (2*g*g+2*g-2)*(A*R-1)-A := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hH) (le_of_lt hT),hTA]
  have hqpos : 0 < (2*g*g+2*g-2)*(A*R-1)-A := by linarith
  have hs : A*(R+9) ≤ (g-3)*(A*R-1) := by nlinarith only [hgT,hpay]
  have hshort : 4*(A*(R+8))+2*((2*g*g+2*g-2)*(A*R-1)-A)+2*A+
      2*(A*R-1)*(2*g*g+2) + (2*(2*(A*R-1))-4*((2*g*g+2*g-2)*(A*R-1)-A)) ≤ 0 := by
    nlinarith only [hs]
  refine ⟨hT,hqpos,hshort,?_,?_⟩
  · have hlong := mul_nonneg (show 0 ≤ 3*g-10-4 by omega) (le_of_lt hqpos)
    nlinarith only [hq,hshort,hlong,hT]
  · nlinarith only [hshort]

#print axioms symbolic
end Tariff509
