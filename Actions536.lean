import Coordinate536
namespace Group536
open Arith536 Coordinate536 Index513
open Action513 FixedHeld447 Defect464 PeriodTable464 CropTable465
local notation "LL" h => CropGroup512.l (Z (6*h)) (R (6*h))
local notation "RR" h => R (6*h)
local notation "ZZ" h => Z (6*h)
local notation "EE" h => CropGroup512.e (ZZ h) (RR h) ((LL h)^(2*h-2))
local notation "XX" h => (EE h)⁻¹*(LL h)⁻¹
set_option maxHeartbeats 1600000

theorem e_eq (h : ℕ) (hh : 3≤h) (i : Fin (6*h+1)) :
    ((EE h) i).val = e h i.val := by
  have he := Actual514.e_chart (2*h) (by omega)
  rw [show 3*(2*h)=6*h by omega] at he
  have ht := he i
  simpa only [e,Chart511.Eidx] using ht

theorem x_iter (g m : ℕ) (hg : 4≤g) (i : Fin (3*g+1)) :
    (((Defects513.CX g)^m) i).val =
      ((DefectChart512.X (3*g))^[m]) i.val := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ,Equiv.Perm.mul_apply,ih,Function.iterate_succ_apply]
    rw [Actual514.cx_chart g hg]

theorem xb_big (h k : ℕ) : xbig h k = Orders513.big (2*h) k := by
  unfold xbig Orders513.big
  split_ifs <;> omega

theorem xb_code (h k : ℕ) (hh : 3≤h) (hk : k<4*h+1) :
    xbcode h (xbig h k)=k ∧
    xbig h k≠0 ∧ (xbig h k%3=1 ↔ xbig h k=1) ∧ (xbig h k=1 ↔ k=0) := by
  unfold xbcode xbig
  split_ifs <;> omega

theorem xs_code (h k : ℕ) (hh : 3≤h) (hk : k<2*h) :
    Orders513.small (2*h) k=0 ∨
      (Orders513.small (2*h) k%3=1 ∧ Orders513.small (2*h) k≠1) := by
  unfold Orders513.small
  split_ifs <;> omega

theorem x_val (h : ℕ) (hh : 3≤h) (i : Fin (6*h+1)) :
    (((XX h)^(2*h)) i).val = xpow h i.val := by
  have hx := x_iter (2*h) (2*h) (by omega)
  unfold Defects513.CX at hx
  rw [show 3*(2*h)=6*h by omega] at hx
  rw [hx]
  have hi := i.isLt
  rcases Orders513.x_cover (2*h) i.val (by omega) (by omega) with ⟨k,hk,he⟩|⟨k,hk,he⟩
  · rw [←he,←show 3*(2*h)=6*h by omega,Chart535.cx_small_power _ _ _ (by omega) hk,
      Nat.add_mod_right,Nat.mod_eq_of_lt hk]
    rcases xs_code h k hh hk with hs|⟨ha,hb⟩
    · simp [xpow,hs]
    · by_cases hz : Orders513.small (2*h) k=0
      · simp [xpow,hz]
      · simp [xpow,hz,ha,hb]
  · rw [←he,←show 3*(2*h)=6*h by omega,Chart535.cx_big_power _ _ _ (by omega) hk]
    rw [←xb_big,←xb_big,show 2*(2*h)+1=4*h+1 by omega]
    have hk' : k<4*h+1 := by omega
    obtain ⟨hc,hz,hm,h1⟩ := xb_code h k hh hk'
    unfold xpow
    rw [if_neg hz]
    by_cases hk0 : k=0
    · subst k
      simp [xbig,wr,show h≠0 by omega,show h≠1 by omega,
        Nat.mod_eq_of_lt (show 2*h<4*h+1 by omega)]
    · have hh1 := fun h => hk0 (h1.mp h)
      rw [if_neg (fun h => hh1 (hm.mp h)),hc,wr_mod _ _ (by omega) (by omega)]

theorem zpos_val (h : ℕ) (hh : 3≤h) (i : Fin (6*h+1)) :
    (((ZZ h)^(3*h-1)) i).val = posz h i.val := by
  rw [LiteralY531.z_power _ _ (by omega)]
  unfold posz
  have hi := i.isLt
  by_cases he : i.val=6*h
  · simp [he]
  · rw [if_neg he,if_neg he,wr_mod _ _ (by omega) (by omega)]

theorem zneg_val (h : ℕ) (hh : 3≤h) (i : Fin (6*h+1)) :
    ((((ZZ h)^(3*h-3))⁻¹) i).val = negz h i.val := by
  have hf : ((((ZZ h)^(3*h-3))⁻¹) i) = (((ZZ h)^(3*h+3)) i) := by
    apply ((ZZ h)^(3*h-3)).injective
    calc
      ((ZZ h)^(3*h-3)) ((((ZZ h)^(3*h-3))⁻¹) i) = i := ((ZZ h)^(3*h-3)).apply_symm_apply i
      _ = ((ZZ h)^(3*h-3)) (((ZZ h)^(3*h+3)) i) := by
        symm
        rw [←Equiv.Perm.mul_apply,←pow_add]
        apply Fin.ext
        rw [show 3*h-3+(3*h+3)=6*h by omega,LiteralY531.z_power _ _ (by omega)]
        have hi := i.isLt
        by_cases he : i.val=6*h
        · simp [he]
        · rw [if_neg he,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rw [hf,LiteralY531.z_power _ _ (by omega)]
  unfold negz
  have hi := i.isLt
  by_cases he : i.val=6*h
  · simp [he]
  · rw [if_neg he,if_neg he,wr_mod _ _ (by omega) (by omega)]

theorem rneg_val (h : ℕ) (hh : 3≤h) (i : Fin (6*h+1)) :
    ((((RR h)^2)⁻¹) i).val = negrot h i.val := by
  let j := (((RR h)^2)⁻¹) i
  have hji : ((RR h)^2) j=i := ((RR h)^2).apply_symm_apply i
  have hV := LiteralY531.rotval (6*h) (by omega) j
  change _ = FourY531.r2 (6*h) j.val at hV
  rw [hji] at hV
  have hj := j.isLt
  change j.val=negrot h i.val
  unfold FourY531.r2 at hV
  unfold negrot
  split_ifs at * <;> omega

end Group536
