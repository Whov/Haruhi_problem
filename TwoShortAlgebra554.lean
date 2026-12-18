import CircleDeck554
import TwoShortCert554
namespace TwoShortAlgebra554
open SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open TwoShortCert554
open scoped Fin.NatCast

section Group
variable {G : Type*} [Group G]

theorem rechart (S τ : G) (hτ : τ*τ=1) :
    let g := τ*S^3
    let ρ := τ*S
    let A := ρ*g⁻¹^2
    let B := ρ*g⁻¹
    let C := S^2*τ*A
    C*A*C⁻¹=τ*(S⁻¹)^5 ∧ C*(B*A)*C⁻¹=τ*(S⁻¹)^7 := by
  intro g ρ A B C
  have hinv : τ⁻¹=τ := inv_eq_of_mul_eq_one_right hτ
  have hA : A=τ*(S⁻¹)^2*τ⁻¹*(S⁻¹)^3*τ⁻¹ := by
    dsimp only [A,ρ,g]
    rw [pow_two]
    group
  have hC : C=τ⁻¹*(S⁻¹)^3*τ⁻¹ := by
    change S^2*τ*A=_
    calc
      _ = S^2*(τ*τ)*(S⁻¹)^2*τ⁻¹*(S⁻¹)^3*τ⁻¹ := by rw [hA]; group
      _ = _ := by rw [hτ]; group
  have hA' : A=τ*(S⁻¹)^2*C := by
    simp only [hA,hC,mul_assoc]
  constructor
  · calc
      C*A*C⁻¹ = τ⁻¹*(S⁻¹)^3*(τ⁻¹*τ)*(S⁻¹)^2 := by
        rw [hA',hC]
        group
      _ = _ := by rw [inv_mul_cancel,hinv,mul_one]; group
  · calc
      C*(B*A)*C⁻¹ = (S^2*τ)*(A*B)*(S^2*τ)⁻¹ := by dsimp only [C]; group
      _ = _ := by simpa only [A,B,ρ,g,mul_assoc] using alternating_pair_conjugacy S τ hτ

theorem minus_unrechart {A D C A' D' : G} (q : ℕ)
    (ha : C*A*C⁻¹=A') (hd : C*D*C⁻¹=D')
    (h : D'^q=A'*(D'^q)⁻¹*A') :
    D^q=A*(D^q)⁻¹*A := by
  apply mul_left_cancel (a:=C)
  apply mul_right_cancel (b:=C⁻¹)
  simp only [←ha,←hd,conjugate_pow] at h
  convert h using 1 <;> group

theorem plus_unrechart {A D C A' D' : G} (q : ℕ)
    (ha : C*A*C⁻¹=A') (hd : C*D*C⁻¹=D')
    (h : (D'^q)⁻¹=A'*D'^q*A') :
    (D^q)⁻¹=A*D^q*A := by
  apply mul_left_cancel (a:=C)
  apply mul_right_cancel (b:=C⁻¹)
  simp only [←ha,←hd,conjugate_pow] at h
  convert h using 1 <;> group
end Group

theorem class3 (n q : ℕ) (hn : 7≤n) (hq : 7*q=n+5) :
    (d n hn)^q = a n hn * ((d n hn)^q)⁻¹ * a n hn := by
  let S := circleS n hn
  let τ := circleTau n hn
  have hτ : τ*τ=1 := circleTau_involution n hn
  have H := rechart S τ hτ
  have H' := Deck554.minus_five S τ n q hq (CircleDeck554.circle_order n hn) hτ
    (by intro i j hi hj; exact CircleDeck554.commute_swaps n hn i j (by omega) (by omega))
  dsimp only at H H'
  unfold d a
  rw [circleRho, circleG]
  exact minus_unrechart q H.1 H.2 H'

theorem class4 (n q : ℕ) (hn : 7≤n) (hq : 7*q+5=n) :
    ((d n hn)^q)⁻¹ = a n hn * (d n hn)^q * a n hn := by
  let S := circleS n hn
  let τ := circleTau n hn
  have hτ : τ*τ=1 := circleTau_involution n hn
  have H := rechart S τ hτ
  have H' := Deck554.plus_five S τ n q hq (CircleDeck554.circle_order n hn) hτ
    (by intro i j hi hj; exact CircleDeck554.commute_swaps n hn i j (by omega) (by omega))
  dsimp only at H H'
  unfold d a
  rw [circleRho,circleG]
  exact plus_unrechart q H.1 H.2 H'
#print axioms class3
#print axioms class4
end TwoShortAlgebra554
