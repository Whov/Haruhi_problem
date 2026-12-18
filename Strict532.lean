import Mathlib.Tactic
namespace Strict532

theorem factorial_margin (n : ℕ) (hn : 26 ≤ n) : n^15 ≤ (n-2).factorial := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => decide
  | succ k ih =>
    let m := 26+k
    have hm : 26≤m := by dsimp [m]; omega
    change (m+1)^15 ≤ (m+1-2).factorial
    change m^15 ≤ (m-2).factorial at ih
    have h : 26*(m+1) ≤ 27*m := by omega
    have hp := Nat.pow_le_pow_left h 15
    simp only [mul_pow] at hp
    have hh : 27^15*m^15≤(26^15:ℕ)*(2*m^15) := by
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)
    have hs : (m+1)^15≤2*m^15 :=
      Nat.le_of_mul_le_mul_left (hp.trans hh) (by decide)
    rw [show m+1-2=(m-2)+1 by omega,Nat.factorial_succ]
    exact hs.trans (Nat.mul_le_mul (by omega) ih)

theorem numerator_margin (n : ℕ) (hn : 26≤n) :
    (n:ℚ)^15 ≤ 2*((n-2).factorial:ℚ)-2*((n:ℚ)-2)-(8*(n:ℚ)-14) := by
  have h := factorial_margin n hn
  have hs : 10*n≤n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have hs' : n^2≤n^15 := Nat.pow_le_pow_right (by omega) (by decide)
  have hQ : (n:ℚ)^15≤((n-2).factorial:ℚ) := by exact_mod_cast h
  have hQ' : 10*(n:ℚ)≤((n-2).factorial:ℚ) := by exact_mod_cast (hs.trans (hs'.trans h))
  linarith only [hQ,hQ']

def t (A r : ℚ) := A*r-1
def q (H A r : ℚ) := H*t A r-A
def d (n H A r : ℚ) := q H A r*(n^2-4*n+1)-2*t A r*(n-1)

theorem denom (n H A r : ℚ) (hn : 26≤n) (hH : 2≤H) (hHx : H≤n^2)
    (hA : 1≤A) (hAx : A≤n^2) (hr : 2≤r) (hrx : r≤n^2) :
    0<d n H A r ∧ d n H A r≤n^8 ∧ 0<q H A r := by
  have hTA : A≤t A r := by unfold t; nlinarith only [hA,hr,mul_nonneg (show 0≤A-1 by linarith) (show 0≤r-2 by linarith)]
  have ht : 0<t A r := by linarith
  have htx : t A r≤n^4 := by
    have h := mul_le_mul hAx hrx (by linarith : 0≤r) (sq_nonneg n)
    unfold t
    nlinarith only [h]
  have hqt : t A r≤q H A r := by
    unfold q
    nlinarith only [hTA,mul_nonneg (show 0≤H-2 by linarith) ht.le]
  have hq : 0<q H A r := lt_of_lt_of_le ht hqt
  have hqx : q H A r≤n^6 := by
    have h := mul_le_mul hHx htx ht.le (sq_nonneg n)
    unfold q
    nlinarith only [h,hA]
  have hdpos : 0<d n H A r := by
    have hgap : 0<n^2-4*n+1-2*(n-1) := by nlinarith only [hn,sq_nonneg (n-26)]
    unfold d
    nlinarith only [mul_pos hgap hq,
      mul_nonneg (sub_nonneg.mpr hqt) (show 0≤2*(n-1) by linarith)]
  have hdx : d n H A r≤n^8 := by
    have Dpos : 0≤n^2-4*n+1 := by nlinarith only [hn,sq_nonneg (n-26)]
    have h := mul_le_mul hqx (show n^2-4*n+1≤n^2 by linarith) Dpos (by positivity : 0≤n^6)
    unfold d
    nlinarith only [h,mul_nonneg ht.le (show 0≤2*(n-1) by linarith)]
  exact ⟨hdpos,hdx,hq⟩

theorem determinant (n H A B r : ℚ) :
    q H B r*d n H A r-q H A r*d n H B r = 2*(n-1)*(A-B) := by
  simp only [d,q,t]
  ring

theorem forward (n H A B r F : ℚ) (hn : 26≤n) (hH : 2≤H) (hHx : H≤n^2)
    (hB : 1≤B) (hBA : 1≤A-B) (hAx : A≤n^2)
    (hr : 2≤r) (hrx : r≤n^2) (hF : n^15≤F) :
    ⌈F*q H A r/d n H A r⌉+1 ≤ ⌈F*q H B r/d n H B r⌉ := by
  obtain ⟨hp,hpx,_⟩ := denom n H A r hn hH hHx (by linarith) hAx hr hrx
  obtain ⟨hs,hsx,_⟩ := denom n H B r hn hH hHx hB (by linarith) hr hrx
  have hn0 : 0≤n := by linarith
  have hG : n≤2*(n-1)*(A-B) := by
    nlinarith only [hn,mul_nonneg (show 0≤2*(n-1) by linarith) (show 0≤A-B-1 by linarith)]
  have hu := mul_le_mul hF hG hn0 (hF.trans' (pow_nonneg hn0 15))
  have hv := mul_le_mul hpx hsx hs.le (pow_nonneg hn0 8)
  have hw : d n H A r*d n H B r≤F*(q H B r*d n H A r-q H A r*d n H B r) := by
    rw [determinant]
    nlinarith only [hu,hv]
  have hh : F*q H A r/d n H A r+1 ≤ F*q H B r/d n H B r := by
    rw [div_add_one hp.ne',div_le_div_iff₀ hp hs]
    nlinarith only [hw]
  have hz := Int.ceil_mono hh
  have hc : ⌈F*q H A r/d n H A r+1⌉ = ⌈F*q H A r/d n H A r⌉+1 := by
    exact Int.ceil_add_intCast _ 1
  rwa [hc] at hz

#print axioms factorial_margin
#print axioms forward
end Strict532
