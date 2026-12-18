import Mathlib.Tactic

namespace Deck554
variable {G : Type*} [Group G]

def shifted (T τ : G) (i : ℕ) := T^i * τ * (T^i)⁻¹

def deck (T τ : G) : ℕ → G
  | 0 => 1
  | q+1 => deck T τ q * shifted T τ q

theorem expand (T τ : G) (q : ℕ) : (τ*T)^q=deck T τ q*T^q := by
  induction q with
  | zero => simp [deck]
  | succ q ih =>
    rw [pow_succ,ih,deck,pow_succ]
    dsimp only [shifted]
    group

theorem centralizes (T τ : G) (q : ℕ) (z : G)
    (h : ∀ i<q, Commute (shifted T τ i) z) : Commute (deck T τ q) z := by
  induction q with
  | zero => exact Commute.one_left _
  | succ q ih =>
    exact (ih (by intro i hi; exact h i (by omega))).mul_left (h q (by omega))

theorem shifted_order (T τ : G) (hτ : τ*τ=1) (i : ℕ) :
    shifted T τ i ^ 2=1 := by
  rw [pow_two]
  dsimp only [shifted]
  calc
    _ = T^i*(τ*τ)*(T^i)⁻¹ := by group
    _ = 1 := by simp [hτ]

theorem deck_order (T τ : G) (hτ : τ*τ=1) (q : ℕ)
    (hm : ∀ i j, i<q → j<q → Commute (shifted T τ i) (shifted T τ j)) :
    deck T τ q ^ 2=1 := by
  induction q with
  | zero => simp [deck]
  | succ q ih =>
    have hc := centralizes T τ q (shifted T τ q)
      (by intro i hi; exact hm i q (by omega) (by omega))
    rw [deck,hc.mul_pow, ih (by intro i j hi hj; exact hm i j (by omega) (by omega)),
      shifted_order T τ hτ, one_mul]

theorem minus_five (S τ : G) (n q : ℕ) (hq : 7*q=n+5) (hS : S^n=1) (hτ : τ*τ=1)
    (hm : ∀ i j, i<q → j<q → Commute (shifted (S⁻¹^7) τ i) (shifted (S⁻¹^7) τ j)) :
    let D := τ*(S⁻¹)^7
    let A := τ*(S⁻¹)^5
    D^q = A*(D^q)⁻¹*A := by
  intro D A
  let T := S⁻¹^7
  have hTc : T^q*S^5=1 := by
    dsimp only [T]
    rw [←pow_mul, hq, inv_pow, pow_add, hS, one_mul, inv_mul_cancel]
  have powE : D^q=deck T τ q*T^q := expand T τ q
  have hOrd : (D^q*A⁻¹)^2=1 := by
    have e : D^q*A⁻¹=deck T τ q*τ⁻¹ := by
      rw [powE]
      dsimp only [A]
      rw [mul_inv_rev,inv_pow,inv_inv]
      calc
        _ = deck T τ q*(T^q*S^5)*τ⁻¹ := by group
        _ = _ := by simp [hTc]
    have hτinv : τ⁻¹=τ := inv_eq_of_mul_eq_one_right hτ
    rw [e,hτinv]
    have hc : Commute (deck T τ q) τ := by
      by_cases hq0 : q=0
      · simp [hq0,deck]
      · have h := centralizes T τ q (shifted T τ 0)
           (by intro i hi; exact hm i 0 hi (by omega))
        simpa [shifted] using h
    rw [hc.mul_pow, deck_order T τ hτ q hm, pow_two,hτ,one_mul]
  have H : D^q*A⁻¹=(D^q*A⁻¹)⁻¹ :=
    eq_inv_iff_mul_eq_one.mpr (by simpa only [pow_two] using hOrd)
  have e := congrArg (fun z => z*A) H
  simpa [mul_inv_rev,mul_assoc] using e

theorem plus_five (S τ : G) (n q : ℕ) (hq : 7*q+5=n) (hS : S^n=1) (hτ : τ*τ=1)
    (hm : ∀ i j, i<q+1 → j<q+1 → Commute (shifted (S⁻¹^7) τ i) (shifted (S⁻¹^7) τ j)) :
    let D := τ*(S⁻¹)^7
    let A := τ*(S⁻¹)^5
    (D^q)⁻¹ = A*D^q*A := by
  intro D A
  let T := S⁻¹^7
  have hTc : T^q*(S⁻¹)^5=1 := by
    dsimp only [T]
    rw [←pow_mul,←pow_add,hq,inv_pow,hS,inv_one]
  have powE : D^q=deck T τ q*T^q := expand T τ q
  have e : D^q*A=deck T τ (q+1) := by
    rw [powE,deck]
    dsimp only [A,shifted]
    have hS5 : (S⁻¹)^5=(T^q)⁻¹ := (inv_eq_of_mul_eq_one_right hTc).symm
    rw [hS5]
    group
  have hOrd : (D^q*A)^2=1 := by rw [e,deck_order T τ hτ _ hm]
  have H : (D^q*A)⁻¹=D^q*A :=
    (eq_inv_iff_mul_eq_one.mpr (by simpa only [pow_two] using hOrd)).symm
  have h := congrArg (fun z => A*z) H
  simpa [mul_inv_rev,←mul_assoc] using h
#print axioms minus_five
#print axioms plus_five
end Deck554
