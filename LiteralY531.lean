import ScalarDefs531
import Actual514

namespace LiteralY531
open Function FixedHeld447 Defect464 PeriodTable464 CropTable465 Action513 Index513 Words513 Crops513
local notation "ZZ" g => Z (3*g)
local notation "RR" g => R (3*g)
local notation "LL" g => CropGroup512.l (ZZ g) (RR g)
local notation "AA" g => CropGroup512.a (ZZ g) (RR g)
local notation "BB" g => CropGroup512.b (ZZ g) (RR g) ((LL g)^(g-2))
local notation "EE" g => CropGroup512.e (ZZ g) (RR g) ((LL g)^(g-2))
local notation "CY" g => Defects513.CY g
local notation "T2" g => (RR g)⁻¹*(RR g)⁻¹*ZZ g
set_option maxHeartbeats 1000000

theorem z_power (D m : ℕ) (hD : 1≤D) (i : Fin (D+1)) :
    (((Z D)^m) i).val = if i.val=D then D else (i.val+m)%D := by
  have hi := i.isLt
  induction m with
  | zero =>
    by_cases h : i.val=D
    · simp [h]
    · simp only [pow_zero,Equiv.Perm.one_apply,if_neg h,Nat.add_zero]
      exact (Nat.mod_eq_of_lt (by omega)).symm
  | succ m ih =>
    rw [pow_succ' (Z D) m,Equiv.Perm.mul_apply]
    change FourSwap512.z D (((Z D)^m) i).val = _
    rw [ih]
    by_cases h : i.val=D
    · simp [h,FourSwap512.z]
    · simp only [if_neg h]
      have ht := Nat.mod_lt (i.val+m) (by omega : 0<D)
      have hz : FourSwap512.z D ((i.val+m)%D)=((i.val+m)%D+1)%D := by
        unfold FourSwap512.z
        rw [if_neg (by omega)]
        split_ifs with hh
        · rw [show (i.val+m)%D+1=D by omega,Nat.mod_self]
        · exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [hz,Nat.mod_add_mod]
      rfl

theorem zval (D : ℕ) (hD : 12≤D) (i : Fin (D+1)) :
    (((Z D)^(D-7)) i).val=FourY531.zp D i.val := by
  rw [z_power D _ (by omega)]
  unfold FourY531.zp
  split_ifs <;> rename_i h
  · rfl
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    omega

theorem rotval (D : ℕ) (hD : 12≤D) (i : Fin (D+1)) :
    (((R D)^2) i).val=FourY531.r2 D i.val := by
  rw [pow_two,rp_val _ (by omega)]
  have := i.isLt
  grind [FourSwap512.rp,FourY531.r2]

theorem tval (g : ℕ) (hg : 4≤g) (i : Fin (3*g+1)) :
    (((T2 g)⁻¹) i).val=FourY531.tid (3*g) i.val := by
  simp only [mul_inv_rev,inv_inv,Equiv.Perm.mul_apply]
  change FourSwap512.zi (3*g) (((RR g) ((RR g) i)).val)=_
  have e : (((RR g) ((RR g) i)).val)=FourSwap512.rp (3*g) i.val := rp_val _ (by omega) i
  rw [e]
  have := i.isLt
  grind [FourSwap512.zi,FourSwap512.rp,FourY531.tid]

theorem lval (g j : ℕ) (hg : 4≤g) (i : Fin (3*g+1)) :
    (((LL g)^j) i).val = ((Period448.f (3*g))^[j]) i.val := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ,Equiv.Perm.mul_apply,ih,Function.iterate_succ_apply]
    rw [ModelValues513.long_val _ (by omega)]

theorem lpoint (g : ℕ) (hg : 4≤g) (i : Fin (3*g+1)) :
    (((LL g)^(2*g-2)) i).val =
       if i.val%3=1 then FourY531.li (3*g) (FourY531.li (3*g) i.val)
       else FourY531.li (3*g) (FourY531.li (3*g) (FourY531.li (3*g) i.val)) := by
  have hi : i.val≤3*g := by have := i.isLt; omega
  rcases Period448.cover g 2 i.val (by omega) (by decide) (by omega) with ⟨j,hj,hjv⟩|⟨j,hj,hjv⟩
  · have hj' : j<2*g+1 := by simpa [Period448.A] using hj
    have hmod : i.val%3≠1 := by
      rw [←hjv]
      simp only [Period448.a]
      split_ifs <;> omega
    have he : (((LL g)^(2*g+1)) i)=i := by
      apply Fin.ext
      rw [lval g _ hg]
      rw [←hjv]
      have h := Period448.phase (f := Period448.f (3*g+2-2)) (e := Period448.a g 2)
        (N := Period448.A g 2) (by simp [Period448.A] <;> omega)
        (fun k hk => Period448.a_step g 2 k (by omega) (by decide) hk)
        (2*g+1) j hj
      have hc : (j+(2*g+1))%(Period448.A g 2)=j := by
        rw [show Period448.A g 2=2*g+1 by simp [Period448.A],Nat.add_mod_right,Nat.mod_eq_of_lt hj']
      rw [hc] at h
      simpa only [Nat.add_sub_cancel] using h
    have hv : ((LL g)^(2*g-2)) i = ((LL g)⁻¹^3) i := by
      rw [inv_pow]
      apply ((LL g)^3).injective
      rw [←Equiv.Perm.mul_apply,←pow_add,show 3+(2*g-2)=2*g+1 by omega,he]
      exact (((LL g)^3).apply_symm_apply i).symm
    rw [if_neg hmod,hv]
    simp only [pow_succ,pow_zero,one_mul,Equiv.Perm.mul_apply]
    rw [Actual514.li_chart g hg,Actual514.li_chart g hg,Actual514.li_chart g hg]
    rfl
  · have hj' : j<g := by simpa [Period448.B] using hj
    have hmod : i.val%3=1 := by
      rw [←hjv]; unfold Period448.b; simp <;> split_ifs <;> omega
    have he : (((LL g)^(2*g)) i)=i := by
      apply Fin.ext
      rw [lval g _ hg]
      rw [←hjv]
      have h := Period448.phase (f := Period448.f (3*g+2-2)) (e := Period448.b g 2)
        (N := Period448.B g 2) (by simp [Period448.B] <;> omega)
        (fun k hk => Period448.b_step g 2 k (by omega) (by decide) hk)
        (2*g) j hj
      have hc : (j+2*g)%(Period448.B g 2)=j := by
        rw [show Period448.B g 2=g by simp [Period448.B], Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj']
      rw [hc] at h
      simpa only [Nat.add_sub_cancel] using h
    have hv : ((LL g)^(2*g-2)) i = ((LL g)⁻¹^2) i := by
      rw [inv_pow]
      apply ((LL g)^2).injective
      rw [←Equiv.Perm.mul_apply,←pow_add,show 2+(2*g-2)=2*g by omega,he]
      exact (((LL g)^2).apply_symm_apply i).symm
    rw [if_pos hmod,hv]
    simp only [pow_succ,pow_zero,one_mul,Equiv.Perm.mul_apply]
    rw [Actual514.li_chart g hg,Actual514.li_chart g hg]
    rfl

def ScalarHit (g : ℕ) : Prop :=
  ∀ j : ℕ, j≤3*g → FourY531.left (3*g) j = FourY531.right (3*g) j

theorem chart (g : ℕ) (hg : 4≤g) (hCore : ScalarHit g) :
    (LL g)^(2*g-2)*(ZZ g)^(3*g-7)*(RR g)^2 =
      (EE g) * ((CY g)^4) * (EE g) * (T2 g)⁻¹ := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  simp only [Equiv.Perm.mul_apply,pow_succ (CY g),pow_zero,one_mul]
  rw [lpoint g hg,zval _ (by omega),rotval _ (by omega)]
  simp only [Actual514.e_chart g hg,Actual514.cy_chart g hg,tval g hg]
  exact hCore i.val (by have := i.isLt; omega)
#print axioms chart
end LiteralY531
