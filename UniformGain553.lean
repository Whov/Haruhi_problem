import UniformReturn553
import UniformSlope553
namespace UniformGain553
open SuperpermutationLowerBound.ChainReturns Slope549
open UniformReturn553
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem large_factorial (n : ℕ) (hn : 18≤n) : 8*n^11≤n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h1 : 18*(n+1)≤19*n := by omega
    have h2 := Nat.pow_le_pow_left h1 11
    simp only [mul_pow] at h2
    have k : (19:ℕ)^11≤2*18^11 := by decide
    have h3 := Nat.mul_le_mul_right (n^11) k
    have h4 : (n+1)^11≤2*n^11 := by
      apply Nat.le_of_mul_le_mul_left (c:=18^11) _ (by decide)
      calc
        _ ≤ 19^11*n^11 := h2
        _ ≤ _ := by convert h3 using 1 <;> ring
    rw [Nat.factorial_succ]
    calc
      _ ≤ 8*(2*n^11) := Nat.mul_le_mul_left _ h4
      _ = 2*(8*n^11) := by ring
      _ ≤ 2*n.factorial := Nat.mul_le_mul_left _ ih
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)


theorem gain (m r : ℕ) (hm : 6≤m) (hr : 4≤r) (hru : r≤3*m) :
    prior m r < lower m := by
  let n := 3*m
  let b := 2*m-1
  let R := GeneralAlt.publicReturn m
  let C : ℚ := (2*R-3:ℕ)
  let f : ℚ := n.factorial
  have hn : 18≤n := by dsimp [n]; omega
  have hs : (18:ℚ)≤n := by exact_mod_cast hn
  have hf : 8*(n:ℚ)^11≤f := by dsimp [f]; exact_mod_cast large_factorial n hn
  have hb : (7:ℚ)≤b := by exact_mod_cast (show 7≤b by dsimp [b]; omega)
  have hbs : (b:ℚ)≤n := by exact_mod_cast (show b≤n by dsimp [b,n]; omega)
  have hr₀ : (4:ℚ)≤r := by exact_mod_cast hr
  have hruQ : (r:ℚ)≤n := by exact_mod_cast hru
  have hR : 6≤R := radius_ge_six m hm
  have hRU : R≤n^2 := (Public530.radius_bounds m hm).2
  have hC : 9≤C := by dsimp [C]; exact_mod_cast (show 9≤2*R-3 by omega)
  have hCs : C≤2*(n:ℚ)^2 := by
    have h : 2*R-3≤2*n^2 := by omega
    dsimp [C]; exact_mod_cast h
  let V := SmallLedger552.width R r
  let W := SmallLedger552.width R 3
  have hV : 8≤V := SmallLedger552.width_ge R _ hR (by omega)
  have hW : 8≤W := SmallLedger552.width_ge R _ hR (by decide)
  have eV : V=C-2/(r:ℚ) := rfl
  have eW : W=C-2/3 := rfl
  have H := UniformSlope553.gap (n:ℚ) f (b:ℚ) C (r:ℚ) hs hf hb hbs hC hCs hr₀ hruQ
  dsimp only at H
  rw [←eV,←eW] at H
  let p := (b:ℚ)+3/2+4/V
  let t := 2*(b:ℚ)-1-1/V
  have h0 : 0≤Q n f t p := by
    have hi : 1/V≤1 := (div_le_one (by linarith)).mpr (by linarith)
    have hj : 4/V≤1 := (div_le_one (by linarith)).mpr (by linarith)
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
  have simplifyPrice :
      SmallWord552.priceP b R 3 = (b:ℚ)+3/2+(25/6)/W := by
    unfold SmallWord552.priceP Endpoints552.endpointLoss
    change (b:ℚ)+3/2+(6+4/(3:ℚ)+1)/(2*W)=_
    field_simp [show W≠0 by linarith] <;> ring
  change bound (n+1) p t <
    bound (n+1) (SmallWord552.priceP b R 3) (2*(b:ℚ)-1-1/W)
  rw [simplifyPrice]
  unfold bound
  simp only [Nat.add_sub_cancel]
  rw [hq,hq]
  have Hceil := Nat.ceil_mono H
  change ⌈Q n f t p+1⌉₊ ≤ ⌈Q n f (2*(b:ℚ)-1-1/W) ((b:ℚ)+3/2+(25/6)/W)⌉₊ at Hceil
  rw [Nat.ceil_add_one h0] at Hceil
  change (_ + ⌈Q n f t p⌉₊) < (_ + ⌈Q n f (2*(b:ℚ)-1-1/W) ((b:ℚ)+3/2+(25/6)/W)⌉₊)
  exact Nat.add_lt_add_left (Nat.lt_of_succ_le Hceil) _

theorem gain_standard (m : ℕ) (hm : 6≤m) : prior m (2*m) < lower m :=
  gain m (2*m) hm (by omega) (by omega)

theorem gain_divisible (k : ℕ) (hk : 2≤k) : prior (3*k) (2*k) < lower (3*k) :=
  gain (3*k) (2*k) (by omega) (by omega) (by omega)

/-- Prior residue-one chart-return formula, using its sharper period when 3 divides m. -/
noncomputable def previousUniform (m : ℕ) : ℕ :=
  if m%3=0 then prior m (2*(m/3)) else prior m (2*m)

theorem gain_previousUniform (m : ℕ) (hm : 6≤m) :
    previousUniform m < lower m := by
  unfold previousUniform
  split_ifs with hd
  · obtain ⟨k,rfl⟩ : ∃ k, m=3*k := ⟨m/3,by omega⟩
    rw [show (3*k)/3=k by omega]
    exact gain_divisible k (by omega)
  · exact gain_standard m hm

#print axioms gain
end UniformGain553
