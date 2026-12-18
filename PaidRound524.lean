import PaidSlope524
namespace PaidRound524
open PaidSlope524
theorem q_nonneg (n b f K u : ℚ) (hn : 27≤n) (hb : 7≤b) (hbn : b≤n)
    (hf : 2*n^2*(n+3)≤f) (hK : 5≤K) (hu : 0≤u) (hu' : u≤1) :
    0≤Q n b f K u := by
  have hn0 : 0≤n := by linarith
  have hd : 3*n≤D n := by unfold D; nlinarith
  have he := mul_le_mul hd (show (2:ℚ)≤2*b-1-u by linarith)
      (by norm_num) (show 0≤D n by linarith)
  have hF : 4*n≤f := by
    have h1 : 0≤n-1 := by linarith
    nlinarith [mul_nonneg (sq_nonneg n) h1]
  have ht : 2≤2*b-1-u := by linarith
  have hJ : 2*f+4*(b+2)≤2*J n f := by
    unfold J
    have h1 := mul_le_mul_of_nonneg_left hF (show 0≤n-3 by linarith)
    nlinarith
  have hS := mul_le_mul_of_nonneg_left ht (show 0≤J n f by linarith)
  have hKu := mul_nonneg (show 0≤K-3 by linarith) hu
  apply div_nonneg
  · unfold N; nlinarith
  · unfold base; linarith

theorem rounding (n b K r : ℚ) (nn : ℕ) (he : n=nn)
    (hn : 27≤nn) (hb : 7≤b) (hbn : b≤n) (hK : 5≤K)
    (hKn : K≤2*n^2) (hr : 3≤r) :
    ⌈Q n b (nn.factorial:ℚ) K (1/(K-2/r))⌉₊ + 1 ≤
      ⌈Q n b (nn.factorial:ℚ) K (1/(K-2/2))⌉₊ := by
  subst n
  have hnq : (27:ℚ)≤nn := by exact_mod_cast hn
  have hx := gap_ge_one nn b nn.factorial K r hnq hb hbn (fac_bound nn hn)
    (fac_bound_small nn hn) hK hKn hr
  have hz : 0<r := by linarith
  have hvr : 2/r≤1 := (div_le_iff₀ hz).mpr (by linarith)
  have hv : 0<K-2/r := by linarith
  have hy := q_nonneg nn b nn.factorial K (1/(K-2/r)) hnq hb hbn
    (fac_bound_small nn hn) hK (by positivity) ((div_le_iff₀ hv).mpr (by linarith))
  rw [← Nat.ceil_add_one hy]
  apply Nat.ceil_mono
  linarith
#print axioms rounding
end PaidRound524
