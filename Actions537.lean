import Chart535
import Coordinate537
namespace Actions537
open Index513 Action513 Coordinate537
local notation "RR" g => R (3*g)
local notation "ZZ" g => Z (3*g)
local notation "SS" g => CropGroup512.s (ZZ g) (RR g)
local notation "EE" g => CropGroup512.e (ZZ g) (RR g) ((CropGroup512.l (ZZ g) (RR g))^(g-2))
local notation "TT" g => ((RR g)⁻¹*(RR g)⁻¹*ZZ g)
set_option maxHeartbeats 2000000

theorem e_eq (g : ℕ) (hg : 5≤g) (i : Fin (3*g+1)) :
    ((EE g) i).val = Arith537.e g i.val := Actual514.e_chart g (by omega) i

theorem y_eq (g : ℕ) (hg : 5≤g) (i : Fin (3*g+1)) :
    (Defects513.CY g i).val=Arith537.y g i.val := Actual514.cy_chart g (by omega) i

theorem rneg_eq (g : ℕ) (hg : 5≤g) (i : Fin (3*g+1)) :
    ((((RR g)^2)⁻¹) i).val=Arith537.rp g i.val := by
  rw [pow_two,mul_inv_rev,rm_val _ (by omega)]
  unfold FourSwap512.rm Arith537.rp
  split_ifs <;> omega

theorem t_eq (g : ℕ) (hg : 5≤g) (i : Fin (3*g+1)) :
    ((TT g) i).val=Arith537.t g i.val := by
  rw [Equiv.Perm.mul_apply,rm_val _ (by omega)]
  change FourSwap512.rm (3*g) (FourSwap512.z (3*g) i.val) = _
  unfold FourSwap512.rm Arith537.t FourSwap512.z
  split_ifs <;> omega

theorem s_eq (g : ℕ) (hg : 5≤g) (i : Fin (3*g+1)) :
    ((SS g) i).val=Arith537.s g i.val := by
  have he : (SS g) = ((ZZ g)⁻¹*(ZZ g)⁻¹*(ZZ g)⁻¹)*(TT g) := by unfold CropGroup512.s; group
  rw [he,Equiv.Perm.mul_apply]
  change FourSwap512.zi (3*g) (FourSwap512.zi (3*g) (FourSwap512.zi (3*g) (((TT g) i).val))) = _
  have hi := ((TT g) i).isLt
  rw [t_eq g hg] at hi ⊢
  have heq : Arith537.s g i.val =
      if Arith537.t g i.val = 3*g then 3*g else if Arith537.t g i.val<3 then 3*g+Arith537.t g i.val-3 else Arith537.t g i.val-3 := rfl
  rw [heq]
  generalize Arith537.t g i.val = j at *
  unfold FourSwap512.zi
  split_ifs <;> omega

theorem m2_eq (g : ℕ) (hg : 5≤g) (i : Fin (3*g+1)) :
    (((ZZ g)^(3*g-2)) i).val=Arith537.m2 g i.val := by
  have hi := i.isLt
  rw [LiteralY531.z_power _ _ (by omega)]
  unfold Arith537.m2
  split_ifs with he hk
  · rfl
  · rw [Nat.mod_eq_of_lt (show i.val+(3*g-2)<3*g by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

def xsmall (g k : ℕ) := if k=0 then 0 else 3*(g-k)+1
def xsc (g i : ℕ) := if i=0 then 0 else g-(i-1)/3
def xbig := Orders513.big
def xbc (g i : ℕ) := if i=1 then 0 else if i=3*g-1 then 1 else if i=3*g then 2
  else if i%3=0 then 2*(g-i/3)+1 else 2*(g-(i+1)/3)+2

theorem xsmall_eq (g k : ℕ) (hk : k<g) : xsmall g k = Orders513.small g k := by
  unfold xsmall Orders513.small
  split_ifs <;> omega

theorem xsmall_code (g k : ℕ) (hg : 5≤g) (hk : k<g) (hz : k≠0) :
    xsmall g k≠0 ∧ xsmall g k%3=1 ∧ xsmall g k≠1 ∧ xsc g (xsmall g k)=k := by
  have hn : 3*(g-k)+1≠0 := by omega
  simp only [xsmall,if_neg hz,xsc,if_neg hn]
  omega

theorem xbig_code (g k : ℕ) (hg : 5≤g) (hk : k<2*g+1) :
    xbc g (xbig g k)=k ∧ xbig g k≠0 ∧ (xbig g k%3=1 ↔ xbig g k=1) ∧ (xbig g k=1 ↔ k=0) := by
  unfold xbc xbig Orders513.big
  split_ifs <;> omega

theorem cx_iter (g m : ℕ) (hg : 5≤g) (i : Fin (3*g+1)) :
    (((Defects513.CX g)^m) i).val = ((DefectChart512.X (3*g))^[m]) i.val := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ,Equiv.Perm.mul_apply,ih,Function.iterate_succ_apply,Actual514.cx_chart g (by omega)]

theorem xp_eq (g : ℕ) (hg : 5≤g) (i : Fin (3*g+1)) :
    (((Defects513.CX g)^(2*g-3)) i).val=Arith537.xp g i.val := by
  change _ = if i.val=0 then xsmall g (g-3)
    else if i.val%3=1 then if i.val=1 then xbig g (2*g-3)
      else xsmall g (wr (xsc g i.val+(g-3)) g)
    else xbig g (wr (xbc g i.val+(2*g-3)) (2*g+1))
  rw [cx_iter g _ hg]
  have hi := i.isLt
  rcases Orders513.x_cover g i.val (by omega) (by omega) with ⟨k,hk,he⟩|⟨k,hk,he⟩
  · rw [←he,Chart535.cx_small_power _ _ _ (by omega) hk,
      show 2*g-3=(g-3)+g by omega,←Nat.add_assoc,Nat.add_mod_right,
      ←xsmall_eq g k hk,←xsmall_eq g _ (Nat.mod_lt _ (by omega))]
    by_cases hz : k=0
    · subst k
      rw [show xsmall g 0=0 by rfl,if_pos rfl,zero_add,Nat.mod_eq_of_lt (by omega)]
    · obtain ⟨hn,hmod,hne,hcode⟩ := xsmall_code g k hg hk hz
      rw [if_neg hn,if_pos hmod,if_neg hne,hcode,wr_mod _ _ (by omega) (by omega)]
  · rw [←he,Chart535.cx_big_power _ _ _ (by omega) hk]
    change xbig g _ = _
    obtain ⟨hc,hz,hm,h1⟩ := xbig_code g k hg hk
    change _ = if xbig g k=0 then xsmall g (g-3)
      else if xbig g k%3=1 then if xbig g k=1 then xbig g (2*g-3)
        else xsmall g (wr (xsc g (xbig g k)+(g-3)) g)
      else xbig g (wr (xbc g (xbig g k)+(2*g-3)) (2*g+1))
    rw [if_neg hz]
    by_cases hk0 : k=0
    · subst k
      rw [show xbig g 0=1 by rfl,if_pos (by decide),if_pos rfl,zero_add,Nat.mod_eq_of_lt (by omega)]
    · have hh1 := fun h => hk0 (h1.mp h)
      rw [if_neg (fun h => hh1 (hm.mp h)),hc,wr_mod _ _ (by omega) (by omega)]

end Actions537
