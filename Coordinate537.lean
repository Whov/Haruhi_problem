import ArithDefs537
import ModelValues513
namespace Coordinate537
def wr (k m : ℕ) : ℕ := if k<m then k else k-m
def sm (h k : ℕ) : ℕ := if k=0 then 1 else 3*(h-k)+1
def lg (h k : ℕ) : ℕ := if k=0 then 0 else if k=1 then 3*h else if k<h+1 then 3*(h-k)+2 else
  if k=h+1 then 3*h-1 else 3*(2*h+1-k)
def sc (h i : ℕ) : ℕ := if i=1 then 0 else h-(i-1)/3
def lc (h i : ℕ) : ℕ := if i=0 then 0 else if i=3*h then 1 else if i=3*h-1 then h+1
  else if i%3=2 then h-(i-2)/3 else 2*h+1-i/3
open Action513 FixedHeld447 Defect464 PeriodTable464 CropTable465 Index513
local notation "LL" h => CropGroup512.l (Z (3*h)) (R (3*h))
local notation "RR" h => R (3*h)
local notation "ZZ" h => Z (3*h)
set_option maxHeartbeats 1000000

theorem wr_mod (k m : ℕ) (hm : 0<m) (hk : k<2*m) : wr k m = k%m := by
  unfold wr
  split_ifs with a
  · exact (Nat.mod_eq_of_lt a).symm
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem lg_a (h k : ℕ) : lg h k = Period448.a h 2 k := by
  unfold lg Period448.a
  simp only [show ¬ (2:ℕ)=0 by decide,show ¬ (2:ℕ)=1 by decide,if_false]
  split_ifs <;> omega
theorem sm_b (h k : ℕ) : sm h k = Period448.b h 2 k := by
  simp only [sm,Period448.b,show ¬ (2:ℕ)=0 by decide,show ¬ (2:ℕ)=1 by decide,if_false]

theorem lg_code (h k : ℕ) (hh : 5≤h) (hk : k<2*h+1) :
    (lg h k)%3≠1 ∧ lc h (lg h k)=k := by
  unfold lg lc
  split_ifs <;> constructor <;> try omega
  all_goals contradiction
theorem sm_code (h k : ℕ) (hh : 5≤h) (hk : k<h) :
    (sm h k)%3=1 ∧ sc h (sm h k)=k := by
  unfold sm sc
  split_ifs <;> omega

theorem lval (h m : ℕ) (hh : 5≤h) (i : Fin (3*h+1)) :
    (((LL h)^m) i).val =
      if i.val%3=1 then sm h ((sc h i.val+m)%h)
      else lg h ((lc h i.val+m)%(2*h+1)) := by
  have hh' : 4≤h := by omega
  have hi : i.val≤3*h+2-2 := by have := i.isLt; omega
  have hver : (((LL h)^m) i).val = ((Period448.f (3*h))^[m]) i.val := by
    clear hi
    induction m generalizing i with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ,Equiv.Perm.mul_apply,ih,Function.iterate_succ_apply]
      rw [ModelValues513.long_val _ (by omega)]
  rw [hver]
  rcases Period448.cover h 2 i.val (by omega) (by decide) hi with ⟨k,hk,he⟩|⟨k,hk,he⟩
  · have hk' : k<2*h+1 := by simp [Period448.A] at hk; omega
    have hph := Period448.phase (f:=Period448.f (3*h+2-2))
      (e:=Period448.a h 2) (N:=Period448.A h 2) (by simp [Period448.A] <;> omega)
      (fun k' hk' => Period448.a_step h 2 k' (by omega) (by decide) hk') m k hk
    have hm : Period448.A h 2 = 2*h+1 := by simp [Period448.A] <;> omega
    rw [←lg_a] at he
    rw [←lg_a, ←lg_a,hm,show 3*h+2-2=3*h by omega] at hph
    rw [←he,if_neg (lg_code h k hh hk').1,(lg_code h k hh hk').2,hph]
  · have hk' : k<h := by simpa [Period448.B] using hk
    have hph := Period448.phase (f:=Period448.f (3*h+2-2))
      (e:=Period448.b h 2) (N:=Period448.B h 2) (by simp [Period448.B]; omega)
      (fun k' hk' => Period448.b_step h 2 k' (by omega) (by decide) hk') m k hk
    have hm : Period448.B h 2 = h := by simp [Period448.B]
    rw [←sm_b] at he
    rw [←sm_b,←sm_b,hm,show 3*h+2-2=3*h by omega] at hph
    rw [←he,if_pos (sm_code h k hh hk').1,(sm_code h k hh hk').2,hph]

theorem sc_lt (h i : ℕ) (hh : 5≤h) (hi : i≤3*h) (hm : i%3=1) : sc h i<h := by
  unfold sc
  split_ifs <;> omega
theorem lc_lt (h i : ℕ) (hh : 5≤h) (hi : i≤3*h) (hm : i%3≠1) : lc h i<2*h+1 := by
  unfold lc
  split_ifs <;> omega

theorem val_pos (h : ℕ) (hh : 5≤h) (i : Fin (3*h+1)) :
    (((LL h)^(h*(2*h+1)-h-5)) i).val = Arith537.lp h i.val := by
  have hi := i.isLt
  let m := h*(2*h+1)-h-5
  have h1 : m = (2*h-1)*h+(h-5) := by
    dsimp only [m]
    have h2 : 2*h-1+1=2*h := by omega
    have h3 := congrArg (fun a : ℕ => a*h) h2
    rw [Nat.add_mul,Nat.one_mul] at h3
    have h4 : h*(2*h+1)=2*h*h+h := by ring
    omega
  have h2 : m = (h-1)*(2*h+1)+(h-4) := by
    dsimp only [m]
    have h3 : h-1+1=h := by omega
    have h4 := congrArg (fun a : ℕ => a*(2*h+1)) h3
    rw [Nat.add_mul,Nat.one_mul] at h4
    omega
  change (((LL h)^m) i).val = if i.val%3=1 then sm h (wr (sc h i.val+(h-5)) h)
    else lg h (wr (lc h i.val+(h-4)) (2*h+1))
  rw [lval h _ hh]
  by_cases hs : i.val%3=1
  · rw [if_pos hs,if_pos hs,wr_mod _ _ (by omega) (by have := sc_lt h i.val hh (by omega) hs; omega),
      h1,show sc h i.val+((2*h-1)*h+(h-5))=(sc h i.val+(h-5))+(2*h-1)*h by ac_rfl,Nat.add_mul_mod_self_right]
  · rw [if_neg hs,if_neg hs,wr_mod _ _ (by omega) (by have := lc_lt h i.val hh (by omega) hs; omega),
      h2,show lc h i.val+((h-1)*(2*h+1)+(h-4))=(lc h i.val+(h-4))+(h-1)*(2*h+1) by ac_rfl,Nat.add_mul_mod_self_right]

end Coordinate537
