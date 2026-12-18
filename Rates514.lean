import LocalRates510
import Tariff509
import Endpoint466
namespace Rates514
open Window482 Grammar483 Window509 LocalRates510

def T (A R : ℤ) := A*R-1
def H (g : ℤ) := 2*g*g+2*g-2
def F (g : ℤ) := 2*g*g+2
def Q (g A R : ℤ) := H g*T A R-A
def C (A R : ℤ) := 2*T A R
def B (A R : ℤ) := A*(R+8)
def run (g A R : ℤ) := 4*B A R+2*Q g A R+2*A+2*T A R*F g
def card (g : ℤ) := 3*g+2
def tariff (g A R : ℤ) : Tariff :=
  ⟨T A R,Q g A R,C A R,card g,T A R*(run g A R-2*C A R)⟩

theorem rate_data (g A R : ℤ) (hg : 5≤g) (hA : 1≤A) (hR : 10≤R) (hpay : 2≤A*(R-9)) :
    RatesLocal (tariff g A R) ∧ Grammar483.Small (tariff g A R) ∧ Fits (tariff g A R) (8*card g-14) := by
  have h := Tariff509.symbolic g A R hg hA hR hpay
  change 0<T A R ∧ 0<Q g A R ∧ run g A R+(2*C A R-4*Q g A R)≤0 ∧
    run g A R+(7*C A R-Q g A R*(card g-7))≤0 ∧
    (2*C A R+2*Q g A R)+run g A R+6*Q g A R*(card g-2)+2*Q g A R*(card g-4)≤
      Q g A R*(8*card g-14) at h
  obtain ⟨hT,hQ,hs,hl,hfit⟩ := h
  have hB : 0≤B A R := by unfold B; positivity
  have hF : 0≤F g := by unfold F; positivity
  have hr : 0≤run g A R := by unfold run; positivity
  have hc : 0≤C A R := by unfold C; omega
  have hn : 17≤card g := by unfold card; omega
  have hqT : 57*T A R≤Q g A R := by
    have hH : 58≤H g := by unfold H; nlinarith [sq_nonneg (g-5)]
    have hTA : A ≤ T A R := by unfold T; nlinarith [mul_nonneg (show 0≤A-1 by omega) (show 0≤R-2 by omega)]
    unfold Q
    nlinarith only [mul_nonneg (sub_nonneg.mpr hH) (le_of_lt hT),hTA]
  have hshift : 5*C A R ≤ Q g A R*(card g-13) := by
    unfold C
    nlinarith only [hqT,hT,mul_nonneg (le_of_lt hQ) (show 0≤card g-17 by omega)]
  have hx : run g A R+(7*C A R-Q g A R*(card g-9)) ≤ 0 := by
    nlinarith only [hshift,hs]
  have hR0 := le_of_lt hT
  refine ⟨?_,?_,?_⟩
  · unfold RatesLocal Tariff.partial Tariff.extra Tariff.run Tariff.toll
    simp only [tariff]
    refine ⟨hT,le_of_lt hQ,?_,?_,by positivity,?_⟩
    · nlinarith [mul_nonneg hR0 hr]
    · exact mul_nonneg hR0 (mul_nonneg (by omega) (by omega))
    · intro a b
      cases a <;> cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Tariff.extra]
      all_goals
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos hR0 hs,
          mul_nonpos_of_nonneg_of_nonpos hR0 hx,
          mul_nonneg hR0 hc,mul_nonneg hR0 (le_of_lt hQ)]
  · unfold Grammar483.Small
    change 14≤card g ∧ 0≤C A R ∧ C A R≤Q g A R*(card g-3)
    refine ⟨by omega,hc,?_⟩
    unfold C
    nlinarith only [hqT,hT,mul_nonneg (le_of_lt hQ) (show 0≤card g-4 by omega)]
  · unfold Fits Tariff.extra Tariff.run Tariff.partial
    simp only [tariff]
    nlinarith only [mul_le_mul_of_nonneg_left hfit hR0]

theorem price (g A R N d L K : ℤ) (hA : 1≤A) (hT : 1≤T A R)
    (hK : K+1≤2*N+1) (hN : A*N≤T A R*d+B A R)
    (hgap : 2*(L+K+1)≤H g*(K+1)+F g-2*d) :
    T A R*(2*C A R*(L+K)-2*Q g A R*K)≤(tariff g A R).cap := by
  have hC : 0≤C A R := by unfold C; omega
  have hd : 2*Q g A R*T A R=C A R*(H g*T A R-A) := by unfold Q C; ring
  have hp := Endpoint466.transfer A (T A R) (H g) N d L K (B A R) (F g) (C A R) (Q g A R)
    hA hT hC hK hd hN hgap
  have he : 2*C A R*B A R+2*Q g A R*T A R+C A R*A+C A R*T A R*F g-2*C A R*T A R =
      (tariff g A R).cap := by unfold tariff run C; simp; ring
  rwa [he] at hp

#print axioms rate_data
#print axioms price
end Rates514
