import Formula520
import PeriodCompare517

namespace Public65520

-- From the archived #65 FrozenStatement, with only a namespace change.
def returnOne (m : ℕ) : ℕ :=
  match m % 6 with
  | 0 => 3 * m + 1
  | 1 => Nat.lcm ((2 * m + 1) / 3) ((7 * m + 2) / 3)
  | 2 => 3 * m + 1
  | 3 => Nat.lcm ((7 * m + 3) / 6) ((11 * m + 3) / 6)
  | 4 => Nat.lcm ((2 * m + 1) / 3) ((7 * m + 2) / 6)
  | _ => Nat.lcm ((7 * m + 1) / 6) ((11 * m + 5) / 6)

theorem period_eq (g : ℕ) (hg : 6≤g) :
    returnOne g = PeriodCompare517.shape ((g-6)/6) ((g-6)%6) := by
  let k : ℕ := (g-6)/6
  have hh : g=6*k+6+(g-6)%6 := by dsimp [k]; omega
  have hm : g%6=(g-6)%6 := by omega
  unfold returnOne
  rw [hm]
  change _ = PeriodCompare517.shape k ((g-6)%6)
  generalize hj : (g-6)%6 = j at hh ⊢
  have hi : j<6 := hj ▸ Nat.mod_lt _ (by decide)
  interval_cases j
  all_goals
    simp only [PeriodCompare517.shape]
    first
    | omega
    | apply congrArg₂ Nat.lcm
      all_goals omega
    | rw [Nat.lcm_comm]
      apply congrArg₂ Nat.lcm <;> omega

-- The archived priceP, priceT, and GenericTransfer.bound reduced at residue two.
def archived (g : ℕ) : ℕ :=
  let K := 3*g+2
  let n := K-1
  let rr : ℚ := (returnOne g:ℚ)-1
  let p : ℚ := (g*(2*g+1):ℕ)+3/(2*rr)
  let t : ℚ := 2*((g:ℚ)^2+(g:ℚ)-1)-1/rr
  let lam := ((n:ℚ)-2)*t-2
  let intercept := 2*t*((n:ℚ)-1)+4*p
  K+(K+1)*n.factorial-3+⌈(lam*(n.factorial:ℚ)-intercept)/((n:ℚ)*lam-2*t)⌉₊

theorem scale (z f P H r : ℚ) (hr : r≠0) :
    let t := H-1/r
    let t₀ := H*r-1
    let p := P+3/(2*r)
    let lam := (z-2)*t-2
    (lam*f-(2*t*(z-1)+4*p))/(z*lam-2*t) =
    (t₀*((z-2)*f-2*(z-1))-2*f*r-4*P*r-6)/((z*z-2*z-2)*t₀-2*z*r) := by
  intro t t₀ p lam
  have hr2 : 2*r≠0 := mul_ne_zero (by norm_num) hr
  have hn : (lam*f-(2*t*(z-1)+4*p))*r = t₀*((z-2)*f-2*(z-1))-2*f*r-4*P*r-6 := by
    dsimp [lam,t,t₀,p]
    field_simp [hr]
    <;> ring
  have hd : (z*lam-2*t)*r=(z*z-2*z-2)*t₀-2*z*r := by
    dsimp [lam,t,t₀]
    field_simp [hr]
    <;> ring
  rw [←hn,←hd,mul_div_mul_right _ _ hr]

theorem archived_eq (g radius : ℕ) (hg : 6≤g) (hr : 10≤radius)
    (he : returnOne g = radius+1) (hrx : radius≤(3*g+2)^2) :
    archived g = Formula520.oldAt g radius := by
  let K := 3*g+2
  let n := K-1
  let r : ℤ := radius
  let P : ℤ := (g:ℤ)*(2*(g:ℤ)+1)
  let t0 : ℤ := (2*((g:ℤ)*(g:ℤ)+(g:ℤ)-1))*r-1
  let f : ℤ := (n.factorial:ℤ)
  let z : ℤ := n
  let u : ℤ := t0*((z-2)*f-2*(z-1))-2*f*r-4*P*r-6
  let v : ℤ := (z*z-2*z-2)*t0-2*z*r
  let t : ℚ := 2*((g:ℚ)^2+(g:ℚ)-1)-1/(r:ℚ)
  have hrr : (0:ℚ)<(r:ℚ) := by dsimp [r]; exact_mod_cast (show 0<radius by omega)
  have hg6 : (6:ℚ)≤(g:ℚ) := by exact_mod_cast (show 6≤g by omega)
  have hrQ : (10:ℚ)≤(r:ℚ) := by dsimp [r]; exact_mod_cast hr
  have hrxQ : (r:ℚ)≤(3*(g:ℚ)+2)^2 := by dsimp [r]; exact_mod_cast hrx
  have hn : (n:ℚ)=3*(g:ℚ)+1 := by
    dsimp [n,K]
    push_cast [Nat.cast_sub (by omega : 1≤3*g+2)]
    ring
  obtain ⟨_,_,ht,_,_,_,hP0,_,_,_,_⟩ :=
    RateCompare517.param_range g (r:ℚ) hg6 hrQ hrxQ
  have ht' : 1≤t := by dsimp [t]; convert ht using 1 <;> ring
  have htp : 0<t := by linarith
  have hPden : 0<(z:ℚ)*(z:ℚ)-2*(z:ℚ)-2-2*(z:ℚ)/t := by
    have ht'' : 2*(g:ℚ)^2+2*(g:ℚ)-2-1/(r:ℚ)=t := by dsimp [t]; ring
    rw [ht''] at hP0
    unfold z
    rw [Int.cast_natCast,hn]
    have hden : (3*(g:ℚ)+1)*(3*(g:ℚ)+1)-2*(3*(g:ℚ)+1)-2-2*(3*(g:ℚ)+1)/t =
        (3*(g:ℚ)+2)^2-4*(3*(g:ℚ)+2)+1-2*(3*(g:ℚ)+2-1)/t := by ring
    rwa [hden]
  have hts : (t0:ℚ)=(r:ℚ)*t := by
    dsimp [t0,t]
    push_cast
    field_simp [hrr.ne']
    <;> ring
  have hvQ : 0<(v:ℚ) := by
    have hx : (v:ℚ)=(r:ℚ)*t*((z:ℚ)*(z:ℚ)-2*(z:ℚ)-2-2*(z:ℚ)/t) := by
      dsimp [v]
      push_cast
      rw [hts]
      field_simp [htp.ne']
      <;> ring
    rw [hx]
    positivity
  have hv : 0<v := by exact_mod_cast hvQ
  have hscale := scale (n:ℚ) (n.factorial:ℚ) ((g:ℚ)*(2*(g:ℚ)+1))
    (2*((g:ℚ)^2+(g:ℚ)-1)) (r:ℚ) hrr.ne'
  dsimp only at hscale
  have hpow : ((2*((g:ℤ)*(g:ℤ)+(g:ℤ)-1):ℤ):ℚ)=2*((g:ℚ)^2+(g:ℚ)-1) := by push_cast; ring
  have huq : (u:ℚ)=
      (2*((g:ℚ)^2+(g:ℚ)-1)*(r:ℚ)-1)*(((n:ℚ)-2)*(n.factorial:ℚ)-2*((n:ℚ)-1))-
        2*(n.factorial:ℚ)*(r:ℚ)-4*((g:ℚ)*(2*(g:ℚ)+1))*(r:ℚ)-6 := by
    dsimp [u]
    push_cast
    change (t0:ℚ)*_ - _ - _ - _ = _
    have hts' : (t0:ℚ)=2*((g:ℚ)^2+(g:ℚ)-1)*(r:ℚ)-1 := by dsimp [t0]; push_cast; ring
    rw [hts']
    dsimp [z,f,P]
    push_cast
    rfl
  have hvq : (v:ℚ)=
      ((n:ℚ)*(n:ℚ)-2*(n:ℚ)-2)*(2*((g:ℚ)^2+(g:ℚ)-1)*(r:ℚ)-1)-2*(n:ℚ)*(r:ℚ) := by
    dsimp [v]
    push_cast
    have hts' : (t0:ℚ)=2*((g:ℚ)^2+(g:ℚ)-1)*(r:ℚ)-1 := by dsimp [t0]; push_cast; ring
    rw [hts']
    dsimp [z]
    push_cast
    rfl
  rw [←huq,←hvq] at hscale
  unfold archived
  rw [he, Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  change _+⌈_⌉₊ = _+((u+v-1)/v).toNat
  rw [←Int.ceil_toNat]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  dsimp only [n,K,r] at hscale
  simp only [Int.cast_natCast] at hscale
  rw [hscale,Compare516.ceil_int_div u v hv]

#print axioms archived_eq
#print axioms period_eq
end Public65520
