import Actions537
import FamilyArithDefs538
namespace CoordFamily539
open Index513 Action513 Coordinate537 Actions537
set_option maxHeartbeats 1800000

local notation "RR" g => R (3*g)
local notation "ZZ" g => Z (3*g)
local notation "LL" g => CropGroup512.l (ZZ g) (RR g)
local notation "EE" g => CropGroup512.e (ZZ g) (RR g) ((LL g)^(g-2))

theorem rplus (g : ℕ) (hg : 5≤g) (i : Fin (3*g+1)) :
    (((RR g)^2) i).val = FamilyArith538.rp2 g i.val := by
  rw [pow_two,rp_val _ (by omega)]
  all_goals rfl

theorem neg_l (g : ℕ) (hg : 5≤g) (i : Fin (3*g+1)) :
    ((((LL g)^(g*(2*g+1)-g-3))⁻¹) i).val = FamilyArith538.lm g i.val := by
  have hm : g+3≤g*(2*g+1) := by
    have := Nat.mul_le_mul_left g (show 2≤2*g+1 by omega)
    omega
  have hc : ((LL g)^(g*(2*g+1)-g-3))⁻¹=(LL g)^(g+3) := by
    rw [show g*(2*g+1)-g-3 = g*(2*g+1)-(g+3) by omega,
      Words513.pow_near _ _ _ hm (Crops513.long_period g (by omega)),inv_inv]
  rw [hc,lval g _ hg]
  change _ = if i.val%3=1 then sm g (wr (sc g i.val+3) g)
    else lg g (wr (lc g i.val+(g+3)) (2*g+1))
  have hi := i.isLt
  by_cases h : i.val%3=1
  · rw [if_pos h,if_pos h,wr_mod _ _ (by omega) (by have := sc_lt g i.val hg (by omega) h; omega),
      show sc g i.val+(g+3)=sc g i.val+3+g by omega,Nat.add_mod_right]
  · rw [if_neg h,if_neg h,wr_mod _ _ (by omega) (by have := lc_lt g i.val hg (by omega) h; omega)]

theorem e2 (g : ℕ) (hg : 5≤g) (i : Fin (3*g+1)) :
    (((EE g)^2) i).val = Arith537.e g (Arith537.e g i.val) := by
  rw [pow_two,Equiv.Perm.mul_apply,e_eq g hg,e_eq g hg]

theorem transfer (g : ℕ) (hg : 5≤g)
    (h : ∀ i : ℕ, i≤3*g →
      FamilyArith538.e g (FamilyArith538.m2 g (FamilyArith538.rp2 g
        (FamilyArith538.lm g (FamilyArith538.e g (FamilyArith538.e g i))))) =
          FamilyArith538.xp g i) :
      (EE g)*(ZZ g)^(3*g-2)*(RR g)^2*((LL g)^(g*(2*g+1)-g-3))⁻¹*(EE g)^2 =
        (Defects513.CX g)^(2*g-3) := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  simp only [Equiv.Perm.mul_apply]
  rw [e_eq g hg,m2_eq g hg,rplus g hg,neg_l g hg,e2 g hg,xp_eq g hg]
  exact h i.val (by have := i.isLt; omega)
#print axioms transfer
end CoordFamily539
