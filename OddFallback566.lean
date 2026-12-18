import Strict532
import PeriodCompare517
namespace OddFallback566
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

theorem nat_round (a b d : ℕ) (hab : b ≤ a) (hd : 0 < d) :
    (((a-b+d-1)/d : ℕ):ℤ) = ⌈((a:ℚ)-(b:ℚ))/(d:ℚ)⌉ := by
  have he : 1≤a-b+d := by omega
  have hd' : (0:ℤ)<(d:ℤ) := by exact_mod_cast hd
  have hq : ((a:ℚ)-(b:ℚ))/(d:ℚ) = (((a:ℤ)-(b:ℤ):ℤ):ℚ)/(d:ℚ) := by push_cast; rfl
  have hceil := ceil_int_div ((a:ℤ)-(b:ℤ)) (d:ℤ) hd'
  rw [hq,show (d:ℚ)=((d:ℤ):ℚ) by norm_cast,hceil,Int.natCast_ediv,
    Nat.cast_sub he,Nat.cast_add,Nat.cast_sub hab]
  norm_num
open Strict532

def radius (g : ℕ) := PeriodCompare517.shape ((g-6)/6) ((g-6)%6)-1

theorem radius_lo (g : ℕ) (hg : 6≤g) : 2≤radius g := by
  have hi := Nat.mod_lt (g-6) (by decide : 0<6)
  unfold radius
  let k := (g-6)/6
  change 2≤PeriodCompare517.shape k ((g-6)%6)-1
  generalize (g-6)%6=j at *
  have lc (a b : ℕ) (ha : 0<a) (hb : 3≤b) : 2≤a.lcm b-1 :=
    Nat.le_sub_of_add_le (hb.trans (Nat.le_of_dvd (Nat.lcm_pos ha (by omega)) (Nat.dvd_lcm_right _ _)))
  interval_cases j <;> simp only [PeriodCompare517.shape]
  all_goals first | omega | exact lc _ _ (by omega) (by omega)

theorem radius_hi (g : ℕ) (hg : 6≤g) : radius g≤(3*g+2)^2 := by
  have h := PeriodCompare517.period_upper ((g-6)/6) ((g-6)%6) (Nat.mod_lt _ (by decide))
  rw [show 18*((g-6)/6)+20+3*((g-6)%6)=3*g+2 by omega] at h
  exact (Nat.sub_le ..).trans h

def correction (n c q : ℕ) : ℕ :=
  let d := q*(n*n-4*n+1)-c*(n-1)
  (2*q*(n-2).factorial-(2*q*(n-2)+q*(8*n-14))+d-1)/d

def hInt (g : ℕ) : ℤ := 2*(g:ℤ)*(g:ℤ)+2*(g:ℤ)-2
def priceA (g : ℕ) (offset : Bool) : ℤ :=
  if offset then ((g*(2*g+1)+3*g:ℕ):ℤ)+1 else ((2*g:ℕ):ℤ)
def tInt (g : ℕ) (offset : Bool) : ℤ := priceA g offset*(radius g:ℤ)-1
def qNat (g : ℕ) (offset : Bool) : ℕ := (hInt g*tInt g offset-priceA g offset).toNat
def cNat (g : ℕ) (offset : Bool) : ℕ := (2*tInt g offset).toNat
def previous (g : ℕ) := correction (3*g+2) (cNat g true) (qNat g true)
def value (g : ℕ) := correction (3*g+2) (cNat g false) (qNat g false)

theorem cast_ceil (n c qn : ℕ) (hn : 26≤n) (p : ℚ)
    (hp : 0<p) (hpeq : p=(qn:ℚ)*((n:ℚ)^2-4*n+1)-(c:ℚ)*((n:ℚ)-1)) :
    (correction n c qn:ℤ) =
      ⌈(2*((n-2).factorial:ℚ)-2*((n:ℚ)-2)-(8*(n:ℚ)-14))*(qn:ℚ)/p⌉ := by
  have hc (a b : ℕ) (h : b≤a) : ((a-b:ℕ):ℚ)=(a:ℚ)-(b:ℚ) := Nat.cast_sub h
  have hD : ((n*n-4*n+1:ℕ):ℚ)=(n:ℚ)^2-4*n+1 := by
    have h : 4*n≤n*n := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.cast_add,hc _ _ h]
    push_cast
    ring
  let lhs := qn*(n*n-4*n+1)
  let rhs := c*(n-1)
  have hl : (lhs:ℚ)-(rhs:ℚ)=p := by
    dsimp [lhs,rhs]
    simp only [Nat.cast_mul,hD,hc _ _ (show 1≤n by omega),Nat.cast_one]
    exact hpeq.symm
  have hr : rhs<lhs := by
    have h : (rhs:ℚ)<(lhs:ℚ) := by linarith only [hl,hp]
    exact_mod_cast h
  have hd : 0<lhs-rhs := Nat.sub_pos_of_lt hr
  have hcast : ((lhs-rhs:ℕ):ℚ)=p := by rwa [hc _ _ hr.le]
  let a := 2*qn*(n-2).factorial
  let b := 2*qn*(n-2)+qn*(8*n-14)
  have hab : (a:ℚ)-(b:ℚ) =
      (2*((n-2).factorial:ℚ)-2*((n:ℚ)-2)-(8*(n:ℚ)-14))*(qn:ℚ) := by
    dsimp [a,b]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
      hc _ _ (show 2≤n by omega),hc _ _ (show 14≤8*n by omega)]
    push_cast
    ring
  have hba : b≤a := by
    have h0 : 0≤(a:ℚ)-(b:ℚ) := by
      rw [hab]
      exact mul_nonneg (le_trans (by positivity) (numerator_margin n hn)) (by positivity)
    have h1 : (b:ℚ)≤(a:ℚ) := sub_nonneg.mp h0
    exact_mod_cast h1
  change (((a-b+(lhs-rhs)-1)/(lhs-rhs):ℕ):ℤ) = _
  rw [nat_round a b _ hba hd,hab,hcast]

theorem cast_tariff (g : ℕ) (offset : Bool) (hq : 0<q (hInt g:ℚ) (priceA g offset:ℚ) (radius g))
    (ht : 0≤t (priceA g offset:ℚ) (radius g)) :
    (qNat g offset:ℚ)=q (hInt g:ℚ) (priceA g offset:ℚ) (radius g) ∧
    (cNat g offset:ℚ)=2*t (priceA g offset:ℚ) (radius g) := by
  have ht' : (tInt g offset:ℚ)=t (priceA g offset:ℚ) (radius g) := by
    unfold tInt t
    push_cast
    rfl
  have hq' : ((hInt g*tInt g offset-priceA g offset:ℤ):ℚ)=
      q (hInt g:ℚ) (priceA g offset:ℚ) (radius g) := by
    push_cast
    rw [ht']
    rfl
  have h1 : 0≤hInt g*tInt g offset-priceA g offset := by
    have h : 0≤((hInt g*tInt g offset-priceA g offset:ℤ):ℚ) := hq' ▸ hq.le
    exact_mod_cast h
  have h2 : 0≤(2*tInt g offset:ℤ) := by
    have h : 0≤(tInt g offset:ℚ) := ht' ▸ ht
    have h' : 0≤tInt g offset := by exact_mod_cast h
    omega
  constructor
  · have h := Int.toNat_of_nonneg h1
    have he := congrArg (fun z : ℤ => (z:ℚ)) h
    simpa only [qNat,Int.cast_natCast,hq'] using he
  · have h := Int.toNat_of_nonneg h2
    have he := congrArg (fun z : ℤ => (z:ℚ)) h
    simpa only [cNat,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat,ht'] using he

theorem eventual (g : ℕ) (hg : 8≤g) : previous g < value g := by
  let n : ℕ := 3*g+2
  let A : ℚ := priceA g true
  let B : ℚ := priceA g false
  let H : ℚ := hInt g
  let r : ℚ := radius g
  let F : ℚ := 2*((n-2).factorial:ℚ)-2*((n:ℚ)-2)-(8*(n:ℚ)-14)
  have hn : 26≤n := by dsimp [n]; omega
  have hnQ : (26:ℚ)≤n := by exact_mod_cast hn
  have hgQ : (8:ℚ)≤g := by exact_mod_cast hg
  have hr : 2≤r := by dsimp [r]; exact_mod_cast radius_lo g (by omega)
  have hrx : r≤(n:ℚ)^2 := by dsimp [r,n]; exact_mod_cast radius_hi g (by omega)
  have hH : 2≤H := by
    dsimp [H,hInt]; push_cast
    nlinarith only [hgQ,sq_nonneg (g:ℚ)]
  have hHx : H≤(n:ℚ)^2 := by
    dsimp [H,hInt,n]; push_cast
    nlinarith only [hgQ,sq_nonneg (g:ℚ)]
  have hB : 1≤B := by dsimp [B,priceA]; push_cast; nlinarith only [hgQ,sq_nonneg (g:ℚ)]
  have hBA : 1≤A-B := by dsimp [A,B,priceA]; push_cast; nlinarith only [hgQ,sq_nonneg ((g:ℚ)-1)]
  have hAx : A≤(n:ℚ)^2 := by
    dsimp [A,priceA,n]; push_cast
    nlinarith only [hgQ,sq_nonneg (g:ℚ)]
  obtain ⟨ha,_,haq⟩ := denom n H A r hnQ hH hHx (by linarith) hAx hr hrx
  obtain ⟨hb,_,hbq⟩ := denom n H B r hnQ hH hHx hB (by linarith) hr hrx
  have hta : 0≤t A r := by unfold t; nlinarith only [mul_nonneg (show 0≤A-1 by linarith) (show 0≤r-2 by linarith),hB,hBA,hr]
  have htb : 0≤t B r := by unfold t; nlinarith only [mul_nonneg (show 0≤B-1 by linarith) (show 0≤r-2 by linarith),hB,hr]
  obtain ⟨hqa,hca⟩ := cast_tariff g true haq hta
  obtain ⟨hqb,hcb⟩ := cast_tariff g false hbq htb
  have h0 := cast_ceil n (cNat g true) (qNat g true) hn _ ha (by rw [hqa,hca]; rfl)
  have h1 := cast_ceil n (cNat g false) (qNat g false) hn _ hb (by rw [hqb,hcb]; rfl)
  rw [hqa] at h0
  rw [hqb] at h1
  change (previous g:ℤ) = _ at h0
  change (value g:ℤ) = _ at h1
  have h := forward n H A B r F hnQ hH hHx hB hBA hAx hr hrx (numerator_margin n hn)
  change ⌈F*q H A r/d n H A r⌉+1 ≤ ⌈F*q H B r/d n H B r⌉ at h
  rw [←h0,←h1] at h
  exact_mod_cast (show (previous g:ℤ)<(value g:ℤ) by omega)

theorem all (g : ℕ) (hg : 6≤g) : previous g < value g := by
  by_cases h : 8≤g
  · exact eventual g h
  · interval_cases g <;> decide +kernel

#print axioms all
end OddFallback566
