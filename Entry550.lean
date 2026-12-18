import Word550
import Entry549
import Slope550

namespace Entry550
open SuperpermutationLowerBound.ChainReturns
open Slope549
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

noncomputable def improved (k : ℕ) : ℕ :=
  let m := 3*k
  let R := GeneralAlt.publicReturn m
  bound (3*m+1) (Word549.priceP (2*m-1) R (2*k)) (Word549.priceT (2*m-1) R (2*k))

def Lower : Prop := ∀ k : ℕ, 2≤k → Almanac.LowerBoundAt (3*(3*k)+1) (improved k)

theorem checked : Lower := by
  intro k hk
  exact Word550.word_general (3*k) k (by omega) hk ⟨1, by omega⟩

theorem gain (k : ℕ) (hk : 2≤k) : Entry549.improved (3*k) < improved k := by
  let m := 3*k
  let n := 3*m
  let b := 2*m-1
  let R := GeneralAlt.publicReturn m
  let C : ℚ := (2*R-3:ℕ)
  let r : ℕ := 2*k
  let f : ℚ := n.factorial
  have hn : 18≤n := by dsimp [n,m]; omega
  have hs : (18:ℚ)≤n := by exact_mod_cast hn
  have hf : 8*(n:ℚ)^11≤f := by dsimp [f]; exact_mod_cast Entry549.large_factorial n hn
  have hb : (7:ℚ)≤b := by exact_mod_cast (show 7≤b by dsimp [b,m]; omega)
  have hbs : (b:ℚ)≤n := by exact_mod_cast (show b≤n by dsimp [b,n]; omega)
  have hr : 4≤r := by dsimp [r]; omega
  have hr₀ : (4:ℚ)≤r := by exact_mod_cast hr
  have hru : 3*(r:ℚ)≤n := by exact_mod_cast (show 3*r≤n by dsimp [r,n,m]; omega)
  have hR : 6≤R := Word549.radius_ge_six m (by dsimp [m]; omega)
  have hRU : R≤n^2 := (Public530.radius_bounds m (by dsimp [m]; omega)).2
  have hC : 9≤C := by dsimp [C]; exact_mod_cast (show 9≤2*R-3 by omega)
  have hCs : C≤2*(n:ℚ)^2 := by
    have h : 2*R-3≤2*n^2 := by omega
    dsimp [C]; exact_mod_cast h
  let V := Ledger549.width R (2*m)
  let W := Ledger549.width R r
  have hV : 8≤V := Ledger549.width_ge R _ hR (by dsimp [m]; omega)
  have hW : 8≤W := Ledger549.width_ge R _ hR hr
  have eV : V=C-2/(3*(r:ℚ)) := by
    dsimp [V,Ledger549.width,C]
    rw [show 2*m=3*r by dsimp [m,r]; omega]
    push_cast <;> ring
  have eW : W=C-2/(r:ℚ) := rfl
  have H := Slope550.gap (n:ℚ) f (b:ℚ) C (r:ℚ) hs hf hb hbs hC hCs hr₀ hru
  change Q n f (2*(b:ℚ)-1-1/(C-2/(3*(r:ℚ)))) ((b:ℚ)+3/2+4/(C-2/(3*(r:ℚ)))) + 1 ≤
    Q n f (2*(b:ℚ)-1-1/(C-2/(r:ℚ))) ((b:ℚ)+3/2+4/(C-2/(r:ℚ))) at H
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
  have simplifyPrice (q : ℕ) (hq : 0<Ledger549.width R q) :
      Word549.priceP b R q = (b:ℚ)+3/2+4/Ledger549.width R q := by
    unfold Word549.priceP
    field_simp [ne_of_gt hq] <;> ring
  change bound (n+1) (Word549.priceP b R (2*m)) (Word549.priceT b R (2*m)) <
    bound (n+1) (Word549.priceP b R r) (Word549.priceT b R r)
  rw [simplifyPrice _ (show 0<V by linarith),simplifyPrice _ (show 0<W by linarith)]
  unfold bound Word549.priceT
  simp only [Nat.add_sub_cancel]
  rw [hq,hq]
  have Hceil := Nat.ceil_mono H
  change ⌈Q n f t p+1⌉₊ ≤ ⌈Q n f (2*(b:ℚ)-1-1/W) ((b:ℚ)+3/2+4/W)⌉₊ at Hceil
  rw [Nat.ceil_add_one h0] at Hceil
  change (_ + ⌈Q n f t p⌉₊) < (_ + ⌈Q n f (2*(b:ℚ)-1-1/W) ((b:ℚ)+3/2+4/W)⌉₊)
  exact Nat.add_lt_add_left (Nat.lt_of_succ_le Hceil) _

theorem n19 : improved 2 = 128405663871953090 := by
  unfold improved Word549.priceP Word549.priceT Ledger549.width bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem n28 : improved 3 = 316181706933654566068878175316 := by
  unfold improved Word549.priceP Word549.priceT Ledger549.width bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem n37 : improved 4 = 14146096500018928498228818733426730010987483 := by
  unfold improved Word549.priceP Word549.priceT Ledger549.width bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

/-- Evaluation of #65's residue-one formula at n=19: m=6, R=65,
r=2 (the explicit special case of the published proof), C=256. -/
theorem public65_n19 :
    bound 19 (11+3/2+(3*2-2)/(2*256)) (2*11-1-2/256) =
      128405663871886476 := by
  unfold bound lam intercept
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem public65_n19_gain :
    improved 2 =
      bound 19 (11+3/2+(3*2-2)/(2*256)) (2*11-1-2/256) + 66614 := by
  rw [n19,public65_n19]

#print axioms checked
#print axioms gain
end Entry550
