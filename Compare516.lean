import Mathlib.Tactic
import Mathlib.Data.Nat.Factorial.Basic
namespace Compare516

theorem factorialGrowth (n : ℕ) (hn : 50 ≤ n) :
    2*n^13 ≤ (n-2).factorial := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ k ih =>
    let n := 50+k
    change 2*(n+1)^13 ≤ (n+1-2).factorial
    have ih := ih (by omega)
    change 2*n^13 ≤ (n-2).factorial at ih
    have hn : 50 ≤ n := by dsimp [n]; omega
    have h : (50*(n+1))^13 ≤ (51*n)^13 :=
      Nat.pow_le_pow_left (by omega) _
    rw [mul_pow,mul_pow] at h
    have h1 : (n+1)^13 ≤ 2*n^13 := by
      have hh : 51^13 ≤ 2*50^13 := by decide
      have hk := Nat.mul_le_mul_right (n^13) hh
      rw [mul_assoc] at hk
      have hh := le_trans h hk
      rw [←mul_assoc, mul_comm 2 (50^13), mul_assoc] at hh
      exact Nat.le_of_mul_le_mul_left hh (by decide)
    rw [show n+1-2 = (n-2)+1 by omega, Nat.factorial_succ]
    calc
      2*(n+1)^13 ≤ 2*(2*n^13) := Nat.mul_le_mul_left _ h1
      _ ≤ 2*((n-2).factorial) := Nat.mul_le_mul_left _ ih
      _ ≤ (n-2+1)*((n-2).factorial) := Nat.mul_le_mul_right _ (by omega)

/-- Sufficient margin for strict improvement after ceilings. -/
theorem margin (x N b b₀ P₀ P₁ : ℚ) (hx : 0 < x)
    (hN : 2*x^13 ≤ N) (hb : b ≤ x^2) (hb₀ : 0 ≤ b₀)
    (hp₁ : 0 < P₁) (hp₀ : 0 < P₀)
    (h₀ : P₀ ≤ x^2) (h₁ : P₁ ≤ x^2) (hd : 1/x^9 ≤ P₀-P₁) :
    (N-b₀)/P₀+1 ≤ (N-b)/P₁ := by
  have hn : 0 ≤ N := le_trans (by positivity) hN
  have hbulk : 2*x^4 ≤ N*(P₀-P₁) := by
    calc
      2*x^4 = (2*x^13)*(1/x^9) := by field_simp
      _ ≤ N*(1/x^9) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hd hn
  have hprod : P₀*P₁ ≤ x^4 := by
    calc
      P₀*P₁ ≤ x^2*x^2 := mul_le_mul h₀ h₁ hp₁.le (by positivity)
      _ = _ := by ring
  have hend : b*P₀ ≤ x^4 := by
    calc
      b*P₀ ≤ x^2*x^2 := mul_le_mul hb h₀ hp₀.le (by positivity)
      _ = _ := by ring
  rw [show (1:ℚ) = P₀/P₀ by field_simp, ← add_div, div_le_div_iff₀ hp₀ hp₁]
  nlinarith only [hbulk,hprod,hend,mul_nonneg hb₀ hp₁.le]

theorem ceil_gain (a b : ℚ) (h : a+1 ≤ b) : ⌈a⌉ + 1 ≤ ⌈b⌉ := by
  simpa using Int.ceil_mono h

/-- Subtract the factorial already included in the common baseline. -/
theorem old_normalize (z f t r P : ℚ) (hz : z ≠ 0) (ht : t ≠ 0)
    (hd : (z*z-2*z-2)*t-2*z*r ≠ 0) :
    (t*((z-2)*f-2*(z-1))-2*f*r-4*P*r-6)/((z*z-2*z-2)*t-2*z*r) - f/z =
    (2*(f/z)-2*(z-1)-(4*P*r+6)/t)/(z*z-2*z-2-2*z*r/t) := by
  have hscaled : z*z-2*z-2-2*z*r/t = ((z*z-2*z-2)*t-2*z*r)/t := by
    field_simp
  rw [hscaled]
  generalize hD : (z*z-2*z-2)*t-2*z*r = D at hd ⊢
  field_simp [hz,ht,hd]
  rw [← hD]
  ring

theorem gap_bound (x R T t u : ℚ) (hx : 2 ≤ x)
    (hR : 0 < R) (hT : 0 < T) (ht : 0 < t) (hu : 0 < u)
    (hRx : R ≤ x^2) (hTx : T ≤ x^4) (htx : t ≤ x^2) (hux : u ≤ x^2) :
    1/x^9 ≤ 2*(x-1)/(R*T*t*u) := by
  have xp : 0 < x := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hRT := mul_le_mul hRx hTx hT.le (show 0 ≤ x^2 by positivity)
  have hRTt := mul_le_mul hRT htx ht.le (show 0 ≤ x^2*x^4 by positivity)
  have hRTtu := mul_le_mul hRTt hux hu.le (show 0 ≤ x^2*x^4*x^2 by positivity)
  calc
    1*(R*T*t*u) ≤ x^2*x^4*x^2*x^2 := by simpa using hRTtu
    _ = x*x^9 := by ring
    _ ≤ 2*(x-1)*x^9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Strict integer improvement from the coarse geometric bounds, uniformly at n ≥ 50. -/
theorem eventual_ceiling (n : ℕ) (hn : 50 ≤ n)
    (R T t u b b₀ P₀ P₁ : ℚ)
    (hR : 0 < R) (hT : 0 < T) (ht : 0 < t) (hu : 0 < u)
    (hRx : R ≤ (n:ℚ)^2) (hTx : T ≤ (n:ℚ)^4)
    (htx : t ≤ (n:ℚ)^2) (hux : u ≤ (n:ℚ)^2)
    (hb : b ≤ (n:ℚ)^2) (hb₀ : 0 ≤ b₀)
    (hp₁ : 0 < P₁) (hp₀ : 0 < P₀)
    (h₀ : P₀ ≤ (n:ℚ)^2) (h₁ : P₁ ≤ (n:ℚ)^2)
    (hd : P₀-P₁ = 2*((n:ℚ)-1)/(R*T*t*u)) :
    let N : ℚ := 2*((n-2:ℕ).factorial:ℚ)-2*((n:ℚ)-2)
    ⌈(N-b₀)/P₀⌉ + 1 ≤ ⌈(N-b)/P₁⌉ := by
  intro N
  have hx : (2:ℚ) ≤ (n:ℚ) := by exact_mod_cast (show 2≤n by omega)
  have hc : ((n-2:ℕ):ℚ)=(n:ℚ)-2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have htiny : 2 ≤ (n-3).factorial := le_trans (by omega : 2 ≤ n-3) (Nat.self_le_factorial _)
  have hnat : 2*(n-2) ≤ (n-2).factorial := by
    conv_rhs => rw [show n-2 = (n-3)+1 by omega, Nat.factorial_succ, mul_comm]
    conv_lhs => rw [show n-2=(n-3)+1 by omega]
    exact Nat.mul_le_mul_right _ htiny
  have hg : 2*((n:ℚ)-2) ≤ ((n-2:ℕ).factorial:ℚ) := by
    rw [←hc]
    exact_mod_cast hnat
  have hf : (2:ℚ)*(n:ℚ)^13 ≤ ((n-2:ℕ).factorial:ℚ) := by
    exact_mod_cast factorialGrowth n hn
  have hN : 2*(n:ℚ)^13 ≤ N := le_trans hf (by dsimp [N]; linarith only [hg])
  have hgap : 1/(n:ℚ)^9 ≤ P₀-P₁ := by
    rw [hd]
    exact gap_bound n R T t u hx hR hT ht hu hRx hTx htx hux
  apply ceil_gain
  exact margin n N b b₀ P₀ P₁ (by linarith) hN hb hb₀ hp₁ hp₀ h₀ h₁ hgap

theorem ceil_int_div (a d : ℤ) (hd : 0 < d) :
    ⌈(a:ℚ)/(d:ℚ)⌉ = (a+d-1)/d := by
  have hdq : (0:ℚ)<(d:ℚ) := by exact_mod_cast hd
  apply le_antisymm
  · apply Int.ceil_le.mpr
    apply (div_le_iff₀ hdq).2
    have h := (Int.ediv_lt_iff_lt_mul hd).mp
      (show (a+d-1)/d < (a+d-1)/d+1 by omega)
    rw [Int.add_mul,one_mul] at h
    exact_mod_cast (show a ≤ (a+d-1)/d*d by omega)
  · by_contra! h
    let c := ⌈(a:ℚ)/(d:ℚ)⌉
    have hc : c+1 ≤ (a+d-1)/d := by dsimp [c]; omega
    have hh := (Int.le_ediv_iff_mul_le hd).mp hc
    rw [Int.add_mul,one_mul] at hh
    have hh' : c*d<a := by omega
    have hq : (c:ℚ)*(d:ℚ)<(a:ℚ) := by exact_mod_cast hh'
    have hc' := (lt_div_iff₀ hdq).2 hq
    exact (not_lt_of_ge (Int.le_ceil _)) hc'

#print axioms ceil_int_div
#print axioms eventual_ceiling
#print axioms gap_bound
#print axioms ceil_gain
#print axioms old_normalize
#print axioms factorialGrowth
#print axioms margin
end Compare516
