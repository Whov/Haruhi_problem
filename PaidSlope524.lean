import Mathlib.Tactic
namespace PaidSlope524
def D (n : ℚ) := n*(n-2)-2
def J (n f : ℚ) := (n-2)*f-2*(n-1)
def base (n b : ℚ) := D n*(2*b-1)-2*n
def N (n b f K u : ℚ) := J n f*(2*b-1-u)-2*f-4*(b+2)+2*(K-3)*u
def Q (n b f K u : ℚ) := N n b f K u / (base n b-D n*u)
def slope (n b f K : ℚ) :=
  4*f-4*n*(n-1)-4*D n*(b+2)+2*(K-3)*base n b
theorem gap (n b f K u v : ℚ)
    (hu : base n b-D n*u ≠ 0) (hv : base n b-D n*v ≠ 0) :
    Q n b f K u - Q n b f K v =
      ((u-v)*slope n b f K) / ((base n b-D n*u)*(base n b-D n*v)) := by
  unfold Q
  field_simp
  unfold N slope J base D
  ring
theorem reciprocal_gap (K r : ℚ) (hK : 5≤K) (hr : 3≤r) :
    1/(3*K^2) ≤ 1/(K-1)-1/(K-2/r) := by
  have h₁ : 0<K-1 := by linarith
  have hz : 0<r := by linarith
  have hh : 2/r ≤ 2/3 := (div_le_iff₀ hz).mpr (by linarith)
  have hh0 : 0≤2/r := by positivity
  have h₂ : 0<K-2/r := by linarith
  have hK0 : 0<K := by linarith
  have identity (z : ℚ) (hz' : K-z ≠ 0) :
      1/(K-1)-1/(K-z) = (1-z)/((K-1)*(K-z)) := by
    field_simp <;> ring
  have he := identity (2/r) h₂.ne' 
  rw [he, le_div_iff₀ (mul_pos h₁ h₂)]
  have hp : (K-1)*(K-2/r) ≤ K*K :=
    mul_le_mul (by linarith) (by linarith) h₂.le hK0.le
  have H : 1/(3*K^2) * ((K-1)*(K-2/r)) ≤ 1/3 := by
    calc _ ≤ 1/(3*K^2)*(K*K) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by field_simp <;> ring
  linarith

theorem gap_ge_one (n b f K r : ℚ) (hn : 27≤n) (hb : 7≤b) (hbn : b≤n)
    (hf : 24*n^10≤f) (hfsmall : 2*n^2*(n+3)≤f)
    (hK : 5≤K) (hKn : K≤2*n^2) (hr : 3≤r) :
    Q n b f K (1/(K-2/2)) - Q n b f K (1/(K-2/r)) ≥ 1 := by
  have hnp : 0<n := by linarith
  have hd : 0<D n := by unfold D; nlinarith
  have hd' : D n≤n^2 := by unfold D; nlinarith
  have hbase : 0<base n b := by
    have h1 : n≤D n := by unfold D; nlinarith
    have h2 := mul_le_mul h1 (show (3:ℚ)≤2*b-1 by linarith)
      (by norm_num) hd.le
    unfold base; linarith
  have hden (u : ℚ) (hu : 0≤u) (hu' : u≤1) :
      0<base n b-D n*u ∧ base n b-D n*u ≤ 2*n^3 := by
    have h1 : n≤D n := by unfold D; nlinarith
    have h2 := mul_le_mul h1 (show (4:ℚ)≤2*b-1 by linarith) (by norm_num) hd.le
    have h3 := mul_le_mul_of_nonneg_left hu' hd.le
    have h4 := mul_le_mul hd' (show 2*b-1≤2*n by linarith)
      (by linarith) (sq_nonneg n)
    have h5 := mul_le_mul_of_nonneg_left hu hd.le
    have h6 : 3*n≤D n := by unfold D; nlinarith
    have h7 := mul_le_mul_of_nonneg_left (show (2:ℚ)≤2*b-2 by linarith) hd.le
    unfold base
    constructor <;> nlinarith
  have hz : 0<r := by linarith
  have hu2r : 0≤2/r := by positivity
  have hu2r' : 2/r≤1 := (div_le_iff₀ hz).mpr (by linarith)
  have hu : 0<K-1 := by linarith
  have hv : 0<K-2/r := by linarith
  have ha := hden (1/(K-1)) (by positivity) ((div_le_iff₀ hu).mpr (by linarith))
  have hb' := hden (1/(K-2/r)) (by positivity) ((div_le_iff₀ hv).mpr (by linarith))
  rw [show (2:ℚ)/2=1 by norm_num,gap _ _ _ _ _ _ ha.1.ne' hb'.1.ne']
  have hs : 2*f≤slope n b f K := by
    have hh1 := mul_le_mul_of_nonneg_left (show n-1≤n by linarith) hnp.le
    have hh2 := mul_le_mul hd' (show b+2≤n+2 by linarith)
      (by linarith) (sq_nonneg n)
    have hh3 := mul_nonneg (show 0≤K-3 by linarith) hbase.le
    unfold slope
    nlinarith
  have hg := reciprocal_gap K r hK hr
  have hkn2 := mul_self_le_mul_self (show 0≤K by linarith) hKn
  have hhg : 1/(12*n^4) ≤ 1/(3*K^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hg' := hhg.trans hg
  have hdenmax := mul_le_mul ha.2 hb'.2 hb'.1.le (show 0≤2*n^3 by positivity)
  have hnummin := mul_le_mul hg' hs (show 0≤2*f by linarith [show (0:ℚ)≤24*n^10 by positivity])
    (show 0≤1/(K-1)-1/(K-2/r) by exact (by positivity : 0≤1/(12*n^4)).trans hg')
  have hf' := mul_le_mul_of_nonneg_left hf (show 0≤1/(12*n^4) by positivity)
  have heq : (1/(12*n^4))*(24*n^10) = (2*n^3)*(2*n^3) / 2 := by
    field_simp
    ring
  apply (le_div_iff₀ (mul_pos ha.1 hb'.1)).mpr
  rw [heq] at hf'
  nlinarith

theorem fac_bound (n : ℕ) (hn : 27≤n) : 24*(n:ℚ)^10≤(n.factorial:ℚ) := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have hnq : (27:ℚ)≤n := by exact_mod_cast hn
    have hh : (n:ℚ)+1≤(28/27)*(n:ℚ) := by linarith
    have hp : ((n:ℚ)+1)^10≤((28/27)*(n:ℚ))^10 :=
      pow_le_pow_left₀ (by positivity) hh 10
    rw [mul_pow] at hp
    have hc : ((28/27:ℚ))^10≤2 := by norm_num
    have hp2 := mul_le_mul_of_nonneg_right hc (show 0≤(n:ℚ)^10 by positivity)
    have hp3 := mul_le_mul_of_nonneg_left (hp.trans hp2) (show (0:ℚ)≤24 by norm_num)
    have hy := mul_le_mul_of_nonneg_right (show (2:ℚ)≤(n:ℚ)+1 by linarith)
      (Nat.cast_nonneg (n.factorial))
    rw [Nat.factorial_succ]
    push_cast
    linarith
theorem fac_bound_small (n : ℕ) (hn : 27≤n) :
    2*(n:ℚ)^2*((n:ℚ)+3)≤(n.factorial:ℚ) := by
  have hnq : (27:ℚ)≤n := by exact_mod_cast hn
  have h1 : (n:ℚ)+3≤2*n := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0≤2*(n:ℚ)^2 by positivity)
  have h3 : (n:ℚ)^3≤(n:ℚ)^10 := pow_le_pow_right₀ (by linarith) (by decide)
  have h4 := fac_bound n hn
  nlinarith [show (0:ℚ)≤(n:ℚ)^10 by positivity]

def ratio (n f p t : ℚ) : ℚ :=
    (((n-2)*t-2)*f-(2*t*(n-1)+4*p))/(n*((n-2)*t-2)-2*t)
theorem ratio_in_u (n b f K u : ℚ) :
    ratio n f (b+2-(K-3)*u/2) (2*b-1-u) = Q n b f K u := by
  unfold ratio Q N J base D
  congr 1 <;> ring
theorem price_to_u (b K r : ℚ) (hr : 0<r) (hc : 0<r*K-2) :
    b+3/2+(3*r-2)/(2*(r*K-2)) = b+2-(K-3)*(1/(K-2/r))/2 ∧
    2*b-1-r/(r*K-2) = 2*b-1-1/(K-2/r) := by
  have hz : K-2/r=(r*K-2)/r := by field_simp <;> ring
  rw [hz,one_div_div]
  constructor <;> field_simp <;> ring
#print axioms ratio_in_u
#print axioms price_to_u
#print axioms fac_bound
#print axioms gap_ge_one
#print axioms gap
#print axioms reciprocal_gap
end PaidSlope524
