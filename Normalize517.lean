import Compare516

namespace Normalize517
theorem new_normalize (n F b T H A : ℚ)
    (hT : T ≠ 0) (hq : H*T-A ≠ 0) :
    let q := H*T-A
    let u := H-A/T
    let D := n^2-4*n+1
    (2*q*F-(2*q*(n-2)+q*b))/(q*D-2*T*(n-1)) =
      (2*F-2*(n-2)-b)/(D-2*(n-1)/u) := by
  intro q u D
  have hqi : q≠0 := hq
  have hscale : u=q/T := by dsimp [u,q]; field_simp
  rw [hscale,div_div_eq_mul_div]
  have hd (c : ℚ) : D-c/q = (q*D-c)/q := by field_simp
  rw [hd,div_div_eq_mul_div]
  have he : (2*q*F-(2*q*(n-2)+q*b)) = (2*F-2*(n-2)-b)*q := by ring
  rw [he,show 2*(n-1)*T = 2*T*(n-1) by ring]

theorem rounded_shift (x : ℚ) (a : ℤ) :
    ⌈x⌉ = ⌈x-(a:ℚ)⌉+a := by rw [Int.ceil_sub_intCast]; omega

theorem norm_zero {g r t : ℚ} (hg : 6≤g) (hr : 10≤r) (ht : 1≤t) :
    (4*g*(2*g+1)*r+6)/(r*t) ≤ (3*g+2)^2 := by
  have hgr : 0≤g := by linarith
  have hrr : 0<r := by linarith
  have htt : 0<t := by linarith
  have hpos : (0:ℚ)≤(3*g+2)^2*r := by positivity
  apply (div_le_iff₀ (mul_pos hrr htt)).2
  have h1 : 4*g*(2*g+1)*r+6 ≤ (3*g+2)^2*r := by
    have hx : 0≤g^2+8*g+3 := by nlinarith [sq_nonneg g]
    nlinarith only [hr,mul_nonneg (show 0≤r by linarith) hx]
  have h2 := mul_le_mul_of_nonneg_left ht hpos
  nlinarith only [h1,h2]

#print axioms new_normalize
#print axioms rounded_shift
#print axioms norm_zero
end Normalize517
