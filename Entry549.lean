import Word549
import Slope549
namespace Entry549
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
open SuperpermutationLowerBound.ChainReturns
open Slope549

noncomputable def improved (m : ℕ) : ℕ :=
  let R := GeneralAlt.publicReturn m
  bound (3*m+1) (Word549.priceP (2*m-1) R (2*m)) (Word549.priceT (2*m-1) R (2*m))

def Lower : Prop :=
  ∀ m : ℕ, 6≤m → Almanac.LowerBoundAt (3*m+1) (improved m)

theorem checked : Lower := Word549.word_general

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

theorem gain (m : ℕ) (hm : 6≤m) :
    bound (3*m+1) (Word530.priceP (2*m-1) (GeneralAlt.publicReturn m))
      (Word530.priceT (2*m-1) (GeneralAlt.publicReturn m)) < improved m := by
  let n := 3*m
  let b := 2*m-1
  let R := GeneralAlt.publicReturn m
  let C := Word530.C R
  let r := 2*m
  let f : ℚ := n.factorial
  have hn : 18≤n := by dsimp [n]; omega
  have hs : (18:ℚ)≤n := by exact_mod_cast hn
  have hf : 8*(n:ℚ)^11≤f := by dsimp [f]; exact_mod_cast large_factorial n hn
  have hb : (7:ℚ)≤b := by exact_mod_cast (show 7≤b by dsimp [b]; omega)
  have hbs : (b:ℚ)≤n := by exact_mod_cast (show b≤n by dsimp [b,n]; omega)
  have hru : (r:ℚ)≤n := by exact_mod_cast (show r≤n by dsimp [r,n]; omega)
  have hrl : (4:ℚ)≤r := by exact_mod_cast (show 4≤r by dsimp [r]; omega)
  have hR : 6≤R := Word549.radius_ge_six m hm
  have hRU : R≤n^2 := (Public530.radius_bounds m hm).2
  have hC : 9≤C := by dsimp [C,Word530.C]; exact_mod_cast (show 9≤2*R-3 by omega)
  have hCs : C≤2*(n:ℚ)^2 := by
    have h : 2*R-3≤2*n^2 := by omega
    dsimp [C,Word530.C]
    exact_mod_cast h
  let p := b+3/2+5/(2*C)
  let t := 2*(b:ℚ)-1-1/C
  have H := slope_gap n f b C r hs hf hb hbs hC hCs hrl hru
  have h0 : 0≤Q n f t p := by
    have hi : 1/C≤1 := (div_le_one (by linarith)).mpr (by linarith)
    have hj : 5/(2*C)≤1 := (div_le_one (by linarith)).mpr (by linarith)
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
  let W := Ledger549.width R r
  have hnew : Word549.priceP b R r = (b:ℚ)+3/2+4/W := by
    have hW : 0<W := lt_of_lt_of_le (by norm_num) (Ledger549.width_ge R r hR (by dsimp [r]; omega))
    dsimp [Word549.priceP,W]
    field_simp [ne_of_gt hW] <;> ring
  change bound (n+1) p t < bound (n+1) (Word549.priceP b R r) (Word549.priceT b R r)
  rw [hnew]
  unfold bound Word549.priceT
  simp only [Nat.add_sub_cancel]
  rw [hq,hq]
  have Hceil := Nat.ceil_mono H
  change ⌈Q n f t p+1⌉₊ ≤ ⌈Q n f (2*(b:ℚ)-1-1/W) ((b:ℚ)+3/2+4/W)⌉₊ at Hceil
  rw [Nat.ceil_add_one h0] at Hceil
  change (_ + ⌈Q n f t p⌉₊) < (_ + ⌈Q n f (2*(b:ℚ)-1-1/W) ((b:ℚ)+3/2+4/W)⌉₊)
  exact Nat.add_lt_add_left (Nat.lt_of_succ_le Hceil) _

theorem n19 : improved 6=128405663871938151 := by
  unfold improved Word549.priceP Word549.priceT Ledger549.width bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem n22 : improved 7=1177536880714520341967 := by
  unfold improved Word549.priceP Word549.priceT Ledger549.width bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem n25 : improved 8=16157609068778373072415405 := by
  unfold improved Word549.priceP Word549.priceT Ledger549.width bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

#print axioms checked
#print axioms gain
#print axioms n19
#print axioms n22
#print axioms n25
end Entry549
