import RateCompare517
import Baseline517
import Normalize517
import NatCeil517
import NoTrunc517
namespace Formula520
def oldAt (g radius : Nat) : Nat :=
  let n := 3*g+2
  let S := (n-1:Nat)
  let r := (radius : ℤ)
  let P := (g:ℤ)*(2*(g:ℤ)+1)
  let t := (2*((g:ℤ)*(g:ℤ)+(g:ℤ)-1))*r-1
  let f := (S.factorial:ℤ)
  let z := (S:ℤ)
  let u := t*((z-2)*f-2*(z-1))-2*f*r-4*P*r-6
  let v := (z*z-2*z-2)*t-2*z*r
  n+(n+1)*S.factorial-3+((u+v-1)/v).toNat


def oldBase (n : ℕ) := n+(n+1)*(n-1).factorial-3

def common (n : ℕ) := n.factorial+(n-1).factorial+(n-2).factorial+n-3

theorem baseline (n : ℕ) (hn : 3≤n) :
    oldBase n+(n-2).factorial = common n := by
  have hf : n.factorial=n*(n-1).factorial := by
    conv_lhs => rw [show n=n-1+1 by omega,Nat.factorial_succ]
    rw [show n-1+1=n by omega]
  unfold oldBase common
  rw [hf]
  exact Baseline517.offset_ge3 n _ _ hn

def oldCorrection (g radius : ℕ) : ℚ :=
  let n : ℕ := 3*g+2
  let r : ℚ := radius
  let t := 2*(g:ℚ)^2+2*(g:ℚ)-2-1/r
  let D := (n:ℚ)^2-4*(n:ℚ)+1
  let N := 2*((n-2:ℕ).factorial:ℚ)-2*((n:ℚ)-2)
  let b₀ := (4*(g:ℚ)*(2*(g:ℚ)+1)*r+6)/(r*t)
  (N-b₀)/(D-2*((n:ℚ)-1)/t)

def newCorrection (g radius : ℕ) : ℚ :=
  let n : ℕ := 3*g+2
  let r : ℚ := radius
  let A := (g:ℚ)*(2*(g:ℚ)+1)+3*(g:ℚ)+1
  let H := 2*(g:ℚ)^2+2*(g:ℚ)-2
  let T := A*r-1
  let u := H-A/T
  let D := (n:ℚ)^2-4*(n:ℚ)+1
  let N := 2*((n-2:ℕ).factorial:ℚ)-2*((n:ℚ)-2)
  (N-(8*(n:ℚ)-14))/(D-2*((n:ℚ)-1)/u)

theorem rounded (g radius : ℕ) (hg : 16≤g) (hr : 10≤radius)
    (hrx : radius≤(3*g+2)^2) :
    ⌈oldCorrection g radius⌉+1 ≤ ⌈newCorrection g radius⌉ := by
  exact RateCompare517.eventual g radius hg (by exact_mod_cast hr) (by exact_mod_cast hrx)

/-- Upper estimate on the old cast-to-Nat increment, which also handles a negative raw ceiling. -/
theorem old_le_of_raw (n : ℕ) (x y : ℚ) (hn : 3≤n)
    (hy : 0≤⌈y⌉) (hxy : ⌈x⌉ = ⌈y⌉ + ((n-2).factorial:ℤ)) :
    (oldBase n + ⌈x⌉.toNat : ℕ) = common n + ⌈y⌉.toNat := by
  have hx : 0≤⌈x⌉ := by omega
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add,Nat.cast_add,Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy,hxy]
  have hb : ((oldBase n:ℕ):ℤ)+((n-2).factorial:ℤ)=(common n:ℤ) := by
    exact_mod_cast baseline n hn
  omega

theorem N_ge_sq (n : ℕ) (hn : 50≤n) :
    (n:ℚ)^2 ≤ 2*((n-2:ℕ).factorial:ℚ)-2*((n:ℚ)-2) := by
  have hs : n^2≤n^13 := Nat.pow_le_pow_right (by omega) (by decide)
  have hF := Compare516.factorialGrowth n hn
  have hsmall : 2*(n-2)≤(n-2).factorial := by
    have hh : 2≤(n-3).factorial :=
      le_trans (by omega : 2≤n-3) (Nat.self_le_factorial _)
    conv_rhs => rw [show n-2=(n-3)+1 by omega,Nat.factorial_succ,mul_comm]
    conv_lhs => rw [show n-2=(n-3)+1 by omega]
    exact Nat.mul_le_mul_right _ hh
  have h1 : (n:ℚ)^2 ≤ ((n-2:ℕ).factorial:ℚ) := by
    exact_mod_cast (show n^2≤(n-2).factorial by omega)
  have h2 : 2*((n:ℚ)-2) ≤ ((n-2:ℕ).factorial:ℚ) := by
    rw [← show ((n-2:ℕ):ℚ)=(n:ℚ)-2 by rw [Nat.cast_sub (by omega)]; norm_num]
    exact_mod_cast hsmall
  linarith only [h1,h2]

theorem old_link (g radius : ℕ) (hg : 16≤g) (hr : 10≤radius)
    (hrx : radius≤(3*g+2)^2) :
    (oldAt g radius:ℤ) = (common (3*g+2):ℤ) + ⌈oldCorrection g radius⌉ := by
  let n : ℕ := 3*g+2
  let S := n-1
  let r : ℤ := radius
  let P : ℤ := (g:ℤ)*(2*(g:ℤ)+1)
  let t0 : ℤ := (2*((g:ℤ)*(g:ℤ)+(g:ℤ)-1))*r-1
  let f : ℤ := (S.factorial:ℤ)
  let z : ℤ := S
  let u : ℤ := t0*((z-2)*f-2*(z-1))-2*f*r-4*P*r-6
  let v : ℤ := (z*z-2*z-2)*t0-2*z*r
  let t : ℚ := 2*(g:ℚ)^2+2*(g:ℚ)-2-1/(r:ℚ)
  let D : ℚ := (n:ℚ)^2-4*(n:ℚ)+1
  let b : ℚ := (4*(g:ℚ)*(2*(g:ℚ)+1)*(r:ℚ)+6)/((r:ℚ)*t)
  have hn : 50≤n := by dsimp [n]; omega
  have hnQ : (n:ℚ)=3*(g:ℚ)+2 := by dsimp [n]; push_cast; rfl
  have hgQ : (6:ℚ)≤(g:ℚ) := by exact_mod_cast (show 6≤g by omega)
  have hrQ : (10:ℚ)≤(r:ℚ) := by dsimp [r]; exact_mod_cast hr
  have hrxQ : (r:ℚ)≤(3*(g:ℚ)+2)^2 := by dsimp [r]; exact_mod_cast hrx
  have hrp : (0:ℚ)<(r:ℚ) := by linarith
  have hz : (z:ℚ)=(n:ℚ)-1 := by
    dsimp [z,S]
    push_cast [Nat.cast_sub (by omega : 1≤n)]
    rfl
  have hP : (P:ℚ) = (g:ℚ)*(2*(g:ℚ)+1) := by dsimp [P]; push_cast; rfl
  have hts : (t0:ℚ)=(r:ℚ)*t := by
    dsimp [t0,t]
    push_cast
    field_simp [hrp.ne']
    <;> ring
  obtain ⟨_,_,ht,_,_,_,hP0,_,_,_,_⟩ :=
    RateCompare517.param_range g (r:ℚ) hgQ hrQ hrxQ
  have ht' : 1≤t := ht
  have htp : 0<t := by linarith
  have hP0' : 0<D-2*((n:ℚ)-1)/t := by
    dsimp [D]; rw [hnQ]; exact hP0
  have hvs : (v:ℚ)=((r:ℚ)*t)*(D-2*((n:ℚ)-1)/t) := by
    dsimp [v]
    push_cast
    rw [hz,hts]
    dsimp [D]
    field_simp [htp.ne']
    <;> ring
  have hvQ : 0<(v:ℚ) := by rw [hvs]; positivity
  have hv : 0<v := by exact_mod_cast hvQ
  have hF : (f:ℚ)/(z:ℚ) = ((n-2:ℕ).factorial:ℚ) := by
    rw [hz]
    unfold f S
    push_cast
    exact Baseline517.factorial_ratio n (by omega)
  have hnQ50 : (50:ℚ)≤(n:ℚ) := by exact_mod_cast hn
  have hzz : (z:ℚ)≠0 := by rw [hz]; linarith
  have ht0 : (t0:ℚ)≠0 := by rw [hts]; positivity
  have hvexpr : ((z:ℚ)*(z:ℚ)-2*(z:ℚ)-2)*(t0:ℚ)-2*(z:ℚ)*(r:ℚ) = (v:ℚ) := by
    dsimp [v]; push_cast; rfl
  have hw := Compare516.old_normalize (z:ℚ) (f:ℚ) (t0:ℚ) (r:ℚ) (P:ℚ) hzz ht0
    (by rw [hvexpr]; exact hvQ.ne')
  have hraw : (u:ℚ)/(v:ℚ)-((n-2:ℕ).factorial:ℚ) = oldCorrection g radius := by
    have hue : (u:ℚ) = (t0:ℚ)*(((z:ℚ)-2)*(f:ℚ)-2*((z:ℚ)-1))-
        2*(f:ℚ)*(r:ℚ)-4*(P:ℚ)*(r:ℚ)-6 := by dsimp [u]; push_cast; rfl
    rw [hue,←hvexpr,←hF,hw,hF,hz,hts,hP]
    have htq : 2*((n:ℚ)-1)*(r:ℚ)/((r:ℚ)*t) = 2*((n:ℚ)-1)/t := by
      field_simp [hrp.ne',htp.ne']
    rw [htq]
    unfold oldCorrection
    change _ = (2*((n-2:ℕ).factorial:ℚ)-2*((n:ℚ)-2)-b)/(D-2*((n:ℚ)-1)/t)
    dsimp [D,b]
    congr 1 <;> ring
  have hb : b≤(n:ℚ)^2 := by
    rw [hnQ]
    exact Normalize517.norm_zero hgQ hrQ ht'
  have hy : 0≤oldCorrection g radius := by
    change 0≤(2*((n-2:ℕ).factorial:ℚ)-2*((n:ℚ)-2)-b)/(D-2*((n:ℚ)-1)/t)
    exact div_nonneg (sub_nonneg.mpr (le_trans hb (N_ge_sq n hn))) hP0'.le
  have hyc : (0:ℤ)≤⌈oldCorrection g radius⌉ := by simpa using Int.ceil_mono hy
  have hceil := Normalize517.rounded_shift ((u:ℚ)/(v:ℚ)) ((n-2).factorial:ℤ)
  push_cast at hceil
  rw [hraw] at hceil
  have hh := old_le_of_raw n ((u:ℚ)/(v:ℚ)) (oldCorrection g radius) (by omega) hyc hceil
  rw [Compare516.ceil_int_div u v hv] at hh
  change ((oldAt g radius):ℤ) = (common n:ℤ) + ⌈oldCorrection g radius⌉
  have hvNat := congrArg (fun x : ℕ => (x:ℤ)) hh
  push_cast at hvNat
  rw [Int.toNat_of_nonneg hyc] at hvNat
  exact hvNat

def newAt (n q d : ℕ) : ℕ :=
  common n +
    (2*q*(n-2).factorial-(2*q*(n-2)+q*(8*n-14))+d-1)/d

theorem new_link (g radius q d : ℕ) (hg : 16≤g) (hr : 10≤radius)
    (hrx : radius≤(3*g+2)^2) (hqpos : 0<q) (hdpos : 0<d)
    (hq : let T := ((g:ℚ)*(2*(g:ℚ)+1)+3*(g:ℚ)+1)*(radius:ℚ)-1
          (q:ℚ) = (2*(g:ℚ)^2+2*(g:ℚ)-2)*T-((g:ℚ)*(2*(g:ℚ)+1)+3*(g:ℚ)+1))
    (hd : let n : ℚ := (3*g+2:ℕ)
          let T := ((g:ℚ)*(2*(g:ℚ)+1)+3*(g:ℚ)+1)*(radius:ℚ)-1
          (d:ℚ) = (q:ℚ)*(n^2-4*n+1)-2*T*(n-1)) :
    (newAt (3*g+2) q d:ℤ) = (common (3*g+2):ℤ)+⌈newCorrection g radius⌉ := by
  let n : ℕ := 3*g+2
  let A : ℚ := (g:ℚ)*(2*(g:ℚ)+1)+3*(g:ℚ)+1
  let H : ℚ := 2*(g:ℚ)^2+2*(g:ℚ)-2
  let T : ℚ := A*radius-1
  have hn : 50≤n := by dsimp [n]; omega
  have hT : 0<T := (RateCompare517.param_range g radius
    (by exact_mod_cast (show 6≤g by omega)) (by exact_mod_cast hr) (by exact_mod_cast hrx)).1
  have hq' : (q:ℚ)=H*T-A := hq
  have hqne : H*T-A≠0 := by rw [←hq']; exact_mod_cast hqpos.ne'
  have hd' : (d:ℚ)=(q:ℚ)*((n:ℚ)^2-4*(n:ℚ)+1)-2*T*((n:ℚ)-1) := hd
  have hnat := NatCeil517.nat_round (2*q*(n-2).factorial) (2*q*(n-2)+q*(8*n-14)) d
    (NoTrunc517.scaled n q hn) hdpos
  have hsub : 14≤8*n := by omega
  have hsub' : 2≤n := by omega
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hsub,Nat.cast_sub hsub',Nat.cast_ofNat] at hnat
  rw [hd',hq'] at hnat
  have he := Normalize517.new_normalize (n:ℚ) ((n-2:ℕ).factorial:ℚ) (8*(n:ℚ)-14) T H A hT.ne' hqne
  dsimp only at he
  change ((newAt n q d):ℤ) = (common n:ℤ)+⌈newCorrection g radius⌉
  unfold newAt
  rw [Nat.cast_add,hnat,he]
  rfl

theorem strict_at (g radius q d : ℕ) (hg : 16≤g) (hr : 10≤radius)
    (hrx : radius≤(3*g+2)^2) (hqpos : 0<q) (hdpos : 0<d)
    (hq : let T := ((g:ℚ)*(2*(g:ℚ)+1)+3*(g:ℚ)+1)*(radius:ℚ)-1
          (q:ℚ) = (2*(g:ℚ)^2+2*(g:ℚ)-2)*T-((g:ℚ)*(2*(g:ℚ)+1)+3*(g:ℚ)+1))
    (hd : let n : ℚ := (3*g+2:ℕ)
          let T := ((g:ℚ)*(2*(g:ℚ)+1)+3*(g:ℚ)+1)*(radius:ℚ)-1
          (d:ℚ) = (q:ℚ)*(n^2-4*n+1)-2*T*(n-1)) :
    oldAt g radius < newAt (3*g+2) q d := by
  have h₁ := old_link g radius hg hr hrx
  have h₂ := new_link g radius q d hg hr hrx hqpos hdpos hq hd
  have h := rounded g radius hg hr hrx
  have hh : (oldAt g radius:ℤ)<(newAt (3*g+2) q d:ℤ) := by rw [h₁,h₂]; omega
  exact_mod_cast hh

#print axioms strict_at
#print axioms new_link
#print axioms old_link
#print axioms rounded
#print axioms old_le_of_raw
end Formula520
