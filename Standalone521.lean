import Public65520
namespace Standalone521
open Formula520

def Aint (g : ℕ) : ℤ := ((g*(2*g+1)+3*g:ℕ):ℤ)+1
def Hint (g : ℕ) : ℤ := 2*(g:ℤ)*(g:ℤ)+2*(g:ℤ)-2
def Tint (g r : ℕ) : ℤ := Aint g*(r:ℤ)-1
def qNat (g r : ℕ) := (Hint g * Tint g r - Aint g).toNat
def cNat (g r : ℕ) := (2*Tint g r).toNat

theorem exact_params (g r : ℕ) (hg : 16≤g) (hr : 10≤r)
    (hrx : r≤(3*g+2)^2) :
    let n := 3*g+2
    let q := qNat g r
    let c := cNat g r
    let d := q*(n*n-4*n+1)-c*(n-1)
    let A : ℚ := (g:ℚ)*(2*(g:ℚ)+1)+3*(g:ℚ)+1
    let T := A*r-1
    0<q ∧ 0<d ∧ (q:ℚ) = (2*(g:ℚ)^2+2*(g:ℚ)-2)*T-A ∧
      (d:ℚ) = (q:ℚ)*((n:ℚ)^2-4*(n:ℚ)+1)-2*T*((n:ℚ)-1) := by
  intro n q c d A T
  let H : ℚ := 2*(g:ℚ)^2+2*(g:ℚ)-2
  let u : ℚ := H-A/T
  have hn : 50≤n := by dsimp [n]; omega
  have hnQ : (n:ℚ)=3*(g:ℚ)+2 := by dsimp [n]; push_cast; rfl
  obtain ⟨ht,_,_,_,hu,_,_,_,hd,_,_⟩ := RateCompare517.param_range g r
    (by exact_mod_cast (show 6≤g by omega)) (by exact_mod_cast hr) (by exact_mod_cast hrx)
  have ht' : 0<T := ht
  have hu' : 1≤u := hu
  have hd' : 0<(n:ℚ)^2-4*(n:ℚ)+1-2*((n:ℚ)-1)/u := by rw [hnQ]; exact hd
  have huq : H*T-A = T*u := by dsimp [u]; field_simp [ht'.ne']
  have hq' : 0<H*T-A := by rw [huq]; exact mul_pos ht' (by linarith)
  have hqcast : ((Hint g * Tint g r - Aint g:ℤ):ℚ)=H*T-A := by
    dsimp [Hint,Tint,Aint,H,T,A]
    push_cast
    ring
  have hccast : ((2*Tint g r:ℤ):ℚ)=2*T := by
    dsimp [Tint,Aint,T,A]
    push_cast
    rfl
  have hqI : 0<Hint g*Tint g r-Aint g := by
    exact_mod_cast (hqcast.symm ▸ hq')
  have hcI : 0<2*Tint g r := by
    have h : (0:ℚ)<2*T := by positivity
    exact_mod_cast (hccast.symm ▸ h)
  have hqQ : (q:ℚ)=H*T-A := by
    change ((Int.toNat (Hint g*Tint g r-Aint g):ℕ):ℚ)=_
    rw [←Int.cast_natCast,Int.toNat_of_nonneg hqI.le,hqcast]
  have hcQ : (c:ℚ)=2*T := by
    change ((Int.toNat (2*Tint g r):ℕ):ℚ)=_
    rw [←Int.cast_natCast,Int.toNat_of_nonneg hcI.le,hccast]
  have hqpos : 0<q := by exact_mod_cast (hqQ.symm ▸ hq')
  have h_nsq : 4*n≤n*n := Nat.mul_le_mul_right _ (by omega)
  let lhs := q*(n*n-4*n+1)
  let rhs := c*(n-1)
  have hlhs : (lhs:ℚ)=(q:ℚ)*((n:ℚ)^2-4*(n:ℚ)+1) := by
    dsimp [lhs]
    push_cast [Nat.cast_sub h_nsq]
    ring
  have hrhs : (rhs:ℚ)=2*T*((n:ℚ)-1) := by
    dsimp [rhs]
    push_cast [Nat.cast_sub (by omega : 1≤n)]
    rw [hcQ]
  have hprod : (q:ℚ)*(2*((n:ℚ)-1)/u)=2*T*((n:ℚ)-1) := by
    rw [hqQ,huq]
    have hu0 : u≠0 := by linarith
    field_simp [hu0]
  have hdiff : 0<(lhs:ℚ)-(rhs:ℚ) := by
    rw [hlhs,hrhs,←hprod,←mul_sub]
    exact mul_pos (by exact_mod_cast hqpos) hd'
  have hdpos : rhs<lhs := by exact_mod_cast (sub_pos.mp hdiff)
  have hdQ : (d:ℚ)=(q:ℚ)*((n:ℚ)^2-4*(n:ℚ)+1)-2*T*((n:ℚ)-1) := by
    change ((lhs-rhs:ℕ):ℚ)=_
    rw [Nat.cast_sub hdpos.le,hlhs,hrhs]
  exact ⟨hqpos,Nat.sub_pos_of_lt hdpos,hqQ,hdQ⟩

theorem radius_ge (g : ℕ) (hg : 6≤g) : 10≤Public65520.returnOne g-1 := by
  unfold Public65520.returnOne
  have hi : g%6<6 := Nat.mod_lt _ (by decide)
  have ll (a b : ℕ) (ha : 0<a) (hb : 11≤b) : 11≤a.lcm b :=
    hb.trans (Nat.le_of_dvd (Nat.lcm_pos ha (by omega)) (Nat.dvd_lcm_right _ _))
  interval_cases h : g%6
  · change 10≤3*g+1-1
    omega
  · exact Nat.le_sub_of_add_le (ll ((2*g+1)/3) ((7*g+2)/3) (by omega) (by omega))
  · change 10≤3*g+1-1
    omega
  · exact Nat.le_sub_of_add_le (ll ((7*g+3)/6) ((11*g+3)/6) (by omega) (by omega))
  · exact Nat.le_sub_of_add_le (ll ((2*g+1)/3) ((7*g+2)/6) (by omega) (by omega))
  · exact Nat.le_sub_of_add_le (ll ((7*g+1)/6) ((11*g+5)/6) (by omega) (by omega))

theorem strict_archived_eventual (g : ℕ) (hg : 16≤g) :
    let r := Public65520.returnOne g-1
    let n := 3*g+2
    let q := qNat g r
    let d := q*(n*n-4*n+1)-cNat g r*(n-1)
    Public65520.archived g < Formula520.newAt n q d := by
  intro r n q d
  have hp := Public65520.period_eq g (by omega)
  have hp' := PeriodCompare517.period_upper ((g-6)/6) ((g-6)%6) (Nat.mod_lt _ (by decide))
  have hidx : 18*((g-6)/6)+20+3*((g-6)%6)=3*g+2 := by omega
  rw [←hp,hidx] at hp'
  have hrx : r≤(3*g+2)^2 := le_trans (Nat.sub_le ..) hp'
  have hr : 10≤r := radius_ge g (by omega)
  obtain ⟨hqpos,hdpos,hq,hd⟩ := exact_params g r hg hr hrx
  rw [Public65520.archived_eq g r (by omega) hr (by dsimp [r] at *; omega) hrx]
  exact Formula520.strict_at g r q d hg hr hrx hqpos hdpos hq hd

/- Same integer computation as the archive, with the old rational ceiling
replaced by its verified integer-scaled form for the finite sweep. -/
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem finite : (List.range 10).all (fun k =>
  let g := k+6
  let r := Public65520.returnOne g-1
  let n := 3*g+2
  let q := qNat g r
  let d := q*(n*n-4*n+1)-cNat g r*(n-1)
  decide (Formula520.oldAt g r < Formula520.newAt n q d)) = true := by
  decide +kernel

theorem strict_archived (g : ℕ) (hg : 6≤g) :
    let r := Public65520.returnOne g-1
    let n := 3*g+2
    let q := qNat g r
    let d := q*(n*n-4*n+1)-cNat g r*(n-1)
    Public65520.archived g < Formula520.newAt n q d := by
  by_cases h : 16≤g
  · exact strict_archived_eventual g h
  · have hmem : g-6 ∈ List.range 10 := List.mem_range.mpr (by omega)
    have hh := List.all_eq_true.mp finite (g-6) hmem
    dsimp only at hh
    rw [show g-6+6=g by omega] at hh
    let R := Public65520.returnOne g
    let r := R-1
    have hr : 10≤r := radius_ge g hg
    have hR : R = r+1 := by dsimp [r]; omega
    have hp := Public65520.period_eq g hg
    have hb := PeriodCompare517.period_upper ((g-6)/6) ((g-6)%6) (Nat.mod_lt _ (by decide))
    rw [←hp,show 18*((g-6)/6)+20+3*((g-6)%6)=3*g+2 by omega] at hb
    have hrx : r≤(3*g+2)^2 := le_trans (Nat.sub_le ..) hb
    change Public65520.archived g < Formula520.newAt (3*g+2) (qNat g r) _
    rw [Public65520.archived_eq g r (by omega) hr hR hrx]
    exact of_decide_eq_true hh

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem endpoint17 :
    let g := 5
    let r := Public65520.returnOne g-1
    let n := 3*g+2
    let q := qNat g r
    let d := q*(n*n-4*n+1)-cNat g r*(n-1)
    Public65520.archived g = 377929702570911 ∧
      Formula520.newAt n q d = 377929702570919 := by
  decide +kernel

#print axioms endpoint17
#print axioms strict_archived
#print axioms exact_params
#print axioms strict_archived_eventual
end Standalone521
