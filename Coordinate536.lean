import ArithDefs536
import Chart535
namespace Coordinate536
open Arith536 Action513 FixedHeld447 Defect464 PeriodTable464 CropTable465 Index513
local notation "LL" h => CropGroup512.l (Z (6*h)) (R (6*h))
local notation "RR" h => R (6*h)
local notation "ZZ" h => Z (6*h)
local notation "EE" h => CropGroup512.e (ZZ h) (RR h) ((LL h)^(2*h-2))
local notation "CX" h => Defects513.CX (2*h)
set_option maxHeartbeats 1000000

theorem wr_mod (k m : ℕ) (hm : 0<m) (hk : k<2*m) : wr k m = k%m := by
  unfold wr
  split_ifs with a
  · exact (Nat.mod_eq_of_lt a).symm
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem lg_a (h k : ℕ) : lg h k = Period448.a (2*h) 2 k := by
  unfold lg Period448.a
  simp only [show ¬ (2:ℕ)=0 by decide,show ¬ (2:ℕ)=1 by decide,if_false]
  split_ifs <;> omega
theorem sm_b (h k : ℕ) : sm h k = Period448.b (2*h) 2 k := by
  simp only [sm,Period448.b,show ¬ (2:ℕ)=0 by decide,show ¬ (2:ℕ)=1 by decide,if_false]

theorem lg_code (h k : ℕ) (hh : 3≤h) (hk : k<4*h+1) :
    (lg h k)%3≠1 ∧ lc h (lg h k)=k := by
  unfold lg lc
  split_ifs <;> constructor <;> try omega
  all_goals contradiction
theorem sm_code (h k : ℕ) (hh : 3≤h) (hk : k<2*h) :
    (sm h k)%3=1 ∧ sc h (sm h k)=k := by
  unfold sm sc
  split_ifs <;> omega

theorem lval (h m : ℕ) (hh : 3≤h) (i : Fin (6*h+1)) :
    (((LL h)^m) i).val =
      if i.val%3=1 then sm h ((sc h i.val+m)%(2*h))
      else lg h ((lc h i.val+m)%(4*h+1)) := by
  have hh' : 4≤2*h := by omega
  have ha : 3*(2*h)=6*h := by omega
  have hi : i.val≤3*(2*h)+2-2 := by have := i.isLt; omega
  have hver : (((LL h)^m) i).val = ((Period448.f (6*h))^[m]) i.val := by
    clear hi
    induction m generalizing i with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ,Equiv.Perm.mul_apply,ih,Function.iterate_succ_apply]
      rw [ModelValues513.long_val _ (by omega)]
  rw [hver]
  rcases Period448.cover (2*h) 2 i.val (by omega) (by decide) hi with ⟨k,hk,he⟩|⟨k,hk,he⟩
  · have hk' : k<4*h+1 := by simp [Period448.A] at hk; omega
    have hph := Period448.phase (f:=Period448.f (3*(2*h)+2-2))
      (e:=Period448.a (2*h) 2) (N:=Period448.A (2*h) 2) (by simp [Period448.A] <;> omega)
      (fun k' hk' => Period448.a_step (2*h) 2 k' (by omega) (by decide) hk') m k hk
    have hm : Period448.A (2*h) 2 = 4*h+1 := by simp [Period448.A] <;> omega
    rw [←lg_a] at he
    rw [←lg_a, ←lg_a,hm,show 3*(2*h)+2-2=6*h by omega] at hph
    rw [←he,if_neg (lg_code h k hh hk').1,(lg_code h k hh hk').2,hph]
  · have hk' : k<2*h := by simpa [Period448.B] using hk
    have hph := Period448.phase (f:=Period448.f (3*(2*h)+2-2))
      (e:=Period448.b (2*h) 2) (N:=Period448.B (2*h) 2) (by simp [Period448.B]; omega)
      (fun k' hk' => Period448.b_step (2*h) 2 k' (by omega) (by decide) hk') m k hk
    have hm : Period448.B (2*h) 2 = 2*h := by simp [Period448.B]
    rw [←sm_b] at he
    rw [←sm_b,←sm_b,hm,show 3*(2*h)+2-2=6*h by omega] at hph
    rw [←he,if_pos (sm_code h k hh hk').1,(sm_code h k hh hk').2,hph]

theorem sc_lt (h i : ℕ) (hh : 3≤h) (hi : i≤6*h) (hm : i%3=1) : sc h i<2*h := by
  unfold sc
  split_ifs <;> omega
theorem lc_lt (h i : ℕ) (hh : 3≤h) (hi : i≤6*h) (hm : i%3≠1) : lc h i<4*h+1 := by
  unfold lc
  split_ifs <;> omega

theorem val_pos (h : ℕ) (hh : 3≤h) (i : Fin (6*h+1)) :
    (((LL h)^(h-2)) i).val = lpos h i.val := by
  have hi := i.isLt
  rw [lval h _ hh]
  unfold lpos
  by_cases hm : i.val%3=1
  · rw [if_pos hm,if_pos hm,wr_mod _ _ (by omega) (by have := sc_lt h i.val hh (by omega) hm; omega)]
  · rw [if_neg hm,if_neg hm,wr_mod _ _ (by omega) (by have := lc_lt h i.val hh (by omega) hm; omega)]

theorem val_neg (h : ℕ) (hh : 3≤h) (i : Fin (6*h+1)) :
    ((((LL h)^((2*h)*(4*h+1)/2-2))⁻¹) i).val = lneg h i.val := by
  let m := h*(4*h+1)-2
  have hm : (2*h)*(4*h+1)/2-2=m := by
    dsimp [m]
    rw [show (2*h)*(4*h+1)= (h*(4*h+1))*2 by ring, Nat.mul_div_cancel _ (by decide : 0<2)]
  rw [hm]
  have hi := i.isLt
  by_cases hsmall : i.val%3=1
  · have hs := sc_lt h i.val hh (by omega) hsmall
    have hr : (((LL h)^(m+(h+2))) i)=i := by
      apply Fin.ext
      rw [lval h _ hh,if_pos hsmall]
      have hq : m+(h+2)=(2*h)*(2*h+1) := by
        dsimp [m]; rw [show h+2=2+h by omega,←Nat.add_assoc,Nat.sub_add_cancel (show 2≤h*(4*h+1) by nlinarith)]
        ring
      rw [hq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs]
      rcases Period448.cover (2*h) 2 i.val (by omega) (by decide) (by omega) with ⟨k,hk,hk'⟩|⟨k,hk,hk'⟩
      · rw [←lg_a] at hk'
        have he := (lg_code h k hh (by simp [Period448.A] at hk; omega)).1
        omega
      · rw [←sm_b] at hk'
        have he := (sm_code h k hh (by simpa [Period448.B] using hk)).2
        rw [←hk',he]
    have hh' : (((LL h)^m)⁻¹) i = ((LL h)^(h+2)) i := by
      apply ((LL h)^m).injective
      calc
        ((LL h)^m) ((((LL h)^m)⁻¹) i) = i := ((LL h)^m).apply_symm_apply i
        _ = ((LL h)^m) (((LL h)^(h+2)) i) := by
          rw [←Equiv.Perm.mul_apply,←pow_add,hr]
    rw [hh',lval h _ hh,if_pos hsmall]
    unfold lneg
    rw [if_pos hsmall,wr_mod _ _ (by omega) (by omega)]
  · have hs := lc_lt h i.val hh (by omega) hsmall
    have hr : (((LL h)^(m+2)) i)=i := by
      apply Fin.ext
      rw [lval h _ hh,if_neg hsmall]
      have hq : m+2=h*(4*h+1) := Nat.sub_add_cancel (by nlinarith)
      rw [hq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hs]
      rcases Period448.cover (2*h) 2 i.val (by omega) (by decide) (by omega) with ⟨k,hk,hk'⟩|⟨k,hk,hk'⟩
      · rw [←lg_a] at hk'
        have he := (lg_code h k hh (by simp [Period448.A] at hk; omega)).2
        rw [←hk',he]
      · rw [←sm_b] at hk'
        have he := (sm_code h k hh (by simpa [Period448.B] using hk)).1
        omega
    have hh' : (((LL h)^m)⁻¹) i = ((LL h)^2) i := by
      apply ((LL h)^m).injective
      calc
        ((LL h)^m) ((((LL h)^m)⁻¹) i) = i := ((LL h)^m).apply_symm_apply i
        _ = ((LL h)^m) (((LL h)^(2)) i) := by
          rw [←Equiv.Perm.mul_apply,←pow_add,hr]
    rw [hh',lval h _ hh,if_neg hsmall]
    unfold lneg
    rw [if_neg hsmall,wr_mod _ _ (by omega) (by omega)]

end Coordinate536
