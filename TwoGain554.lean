import TwoShortWord554
import UniformGain553
import UniformSamples553
import TwoSlope554
import FallbackGain554
namespace TwoGain554
open SuperpermutationLowerBound.ChainReturns Slope549 UniformReturn553 TwoShortWord554
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
theorem gain (m : ℕ) (hm : 6≤m) :
    lower m < boundAt m := by
  let n := 3*m
  let b := 2*m-1
  let R := GeneralAlt.publicReturn m
  let C : ℚ := (2*R-3:ℕ)
  let f : ℚ := n.factorial
  have hn : 18≤n := by dsimp [n]; omega
  have hs : (18:ℚ)≤n := by exact_mod_cast hn
  have hf : 8*(n:ℚ)^11≤f := by dsimp [f]; exact_mod_cast UniformGain553.large_factorial n hn
  have hb : (7:ℚ)≤b := by exact_mod_cast (show 7≤b by dsimp [b]; omega)
  have hbs : (b:ℚ)≤n := by exact_mod_cast (show b≤n by dsimp [b,n]; omega)
  have hR : 6≤R := radius_ge_six m hm
  have hRU : R≤n^2 := (Public530.radius_bounds m hm).2
  have hC : 9≤C := by dsimp [C]; exact_mod_cast (show 9≤2*R-3 by omega)
  have hCs : C≤2*(n:ℚ)^2 := by
    have h : 2*R-3≤2*n^2 := by omega
    dsimp [C]; exact_mod_cast h
  let V := SmallLedger552.width R 3
  let W := SmallLedger552.width R 2
  have hV : 8≤V := SmallLedger552.width_ge R _ hR (by decide)
  have hW : 8≤W := SmallLedger552.width_ge R _ hR (by decide)
  have eV : V=C-2/3 := rfl
  have eW : W=C-1 := by dsimp [W,SmallLedger552.width,C]; norm_num
  have H := TwoSlope554.gap (n:ℚ) f (b:ℚ) C hs hf hb hbs hC hCs
  dsimp only at H
  rw [←eV,←eW] at H
  let p := (b:ℚ)+3/2+(25/6)/V
  let t := 2*(b:ℚ)-1-1/V
  have h0 : 0≤Q n f t p := by
    have hi : 1/V≤1 := (div_le_one (by linarith)).mpr (by linarith)
    have hj : (25/6)/V≤1 := (div_le_one (by linarith)).mpr (by linarith)
    have ht : 3≤t := by dsimp [t]; linarith
    have hp : p≤2*(n:ℚ) := by dsimp [p]; linarith
    have hN8 : 8*(n:ℚ)≤f := by
      have h1 : (1:ℚ)≤(n:ℚ)^10 := one_le_pow₀ (by linarith)
      have h2 : (n:ℚ)≤(n:ℚ)^11 := by
        rw [show (11:ℕ)=10+1 by decide,pow_succ]
        nlinarith [mul_le_mul_of_nonneg_right h1 (show 0≤(n:ℚ) by positivity)]
      linarith
    have hN : (n:ℚ)≤f := by linarith
    have hJ : f≤J n f := by
      unfold J
      have h := mul_le_mul (show (2:ℚ)≤(n:ℚ)-3 by linarith) hN
        (show 0≤(n:ℚ) by positivity) (show 0≤(n:ℚ)-3 by linarith)
      nlinarith
    have hD : 3*(n:ℚ)≤D n := by unfold D; nlinarith
    have hx := mul_le_mul ht hJ (show 0≤f by linarith) (show 0≤t by linarith)
    have hy := mul_le_mul hD ht (by norm_num : (0:ℚ)≤3)
      (show 0≤D n by linarith)
    unfold Q num den
    exact div_nonneg (by linarith) (by linarith)
  have hq (t p : ℚ) :
      ((lam n t*f-intercept n p t)/((n:ℚ)*lam n t-2*t)) = Q n f t p := by
    unfold Q num den D J lam intercept
    congr 1 <;> ring
  have p3 :
      SmallWord552.priceP b R 3 = p := by
    unfold SmallWord552.priceP Endpoints552.endpointLoss
    change (b:ℚ)+3/2+(6+4/(3:ℚ)+1)/(2*V)=_
    dsimp only [p]
    field_simp [show V≠0 by linarith] <;> ring
  have p2 :
      SmallWord552.priceP b R 2 = (b:ℚ)+3/2+(9/2)/W := by
    unfold SmallWord552.priceP Endpoints552.endpointLoss
    change (b:ℚ)+3/2+(6+4/(2:ℚ)+1)/(2*W)=_
    field_simp [show W≠0 by linarith] <;> ring
  change bound (n+1) (SmallWord552.priceP b R 3) t <
    bound (n+1) (SmallWord552.priceP b R 2) (2*(b:ℚ)-1-1/W)
  rw [p3,p2]
  unfold bound
  simp only [Nat.add_sub_cancel]
  rw [hq,hq]
  have Hceil := Nat.ceil_mono H
  change ⌈Q n f t p+1⌉₊ ≤ ⌈Q n f (2*(b:ℚ)-1-1/W) ((b:ℚ)+3/2+(9/2)/W)⌉₊ at Hceil
  rw [Nat.ceil_add_one h0] at Hceil
  change (_ + ⌈Q n f t p⌉₊) < (_ + ⌈Q n f (2*(b:ℚ)-1-1/W) ((b:ℚ)+3/2+(9/2)/W)⌉₊)
  exact Nat.add_lt_add_left (Nat.lt_of_succ_le Hceil) _

theorem gain_old_portfolio (m : ℕ) (hm : 6≤m) :
    max (UniformGain553.previousUniform m) (FallbackGain554.fallback m) < boundAt m :=
  (FallbackGain554.gain_both m hm).trans (gain m hm)
theorem gain31 : boundAt 10 = lower 10 + 1923821803312404921 := by
  rw [val31,UniformSamples553.n31] <;> decide

theorem gain34 : boundAt 11 = lower 11 + 23761508313106600338601 := by
  rw [val34,UniformSamples553.n34] <;> decide
#print axioms gain31
#print axioms gain34
#print axioms gain
#print axioms gain_old_portfolio
end TwoGain554
