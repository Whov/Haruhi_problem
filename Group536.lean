import Actions536
namespace Group536
open Arith536 Coordinate536 Index513
open Action513 FixedHeld447 Defect464 PeriodTable464 CropTable465
local notation "LL" h => CropGroup512.l (Z (6*h)) (R (6*h))
local notation "RR" h => R (6*h)
local notation "ZZ" h => Z (6*h)
local notation "EE" h => CropGroup512.e (ZZ h) (RR h) ((LL h)^(2*h-2))
local notation "XX" h => (EE h)⁻¹*(LL h)⁻¹
set_option maxHeartbeats 1600000

theorem even_of (h : ℕ) (hh : 3≤h)
    (harith : ∀ i : ℕ, i≤6*h →
      lpos h (posz h (negrot h (negz h (lneg h (e h i))))) = e h (xpow h i)) :
    Chart535.ScalarGoal (2*h) := by
  unfold Chart535.ScalarGoal Defects513.CX
  rw [show 3*(2*h)=6*h by omega,show 2*h/2=h by omega]
  have hg : 2*(2*h)+1=4*h+1 := by omega
  rw [hg]
  have he : 3*(2*h)/2=3*h := by omega
  -- The dimension rewrite can leave an equivalent expression in the exponent.
  simp only [he,show 6*h/2=3*h by omega]
  let a := (LL h)^(h-2)*(ZZ h)^(3*h-1)
  let b := (LL h)^((2*h)*(4*h+1)/2-2)*(ZZ h)^(3*h-3)
  let x := (XX h)^(2*h)
  change a = (EE h)*x*(EE h)⁻¹*b*(RR h)^2
  have H : a*((RR h)^2)⁻¹*((ZZ h)^(3*h-3))⁻¹*
      (((LL h)^((2*h)*(4*h+1)/2-2))⁻¹)*(EE h) = (EE h)*x := by
    unfold a x
    apply Equiv.ext
    intro i
    apply Fin.ext
    simp only [Equiv.Perm.mul_apply]
    rw [val_pos h hh,zpos_val h hh,rneg_val h hh,zneg_val h hh,val_neg h hh,e_eq h hh,
        e_eq h hh,x_val h hh]
    exact harith i.val (by have := i.isLt; omega)
  calc
    a = (a*((RR h)^2)⁻¹*((ZZ h)^(3*h-3))⁻¹*
      (((LL h)^((2*h)*(4*h+1)/2-2))⁻¹)*(EE h))*(EE h)⁻¹*b*(RR h)^2 := by unfold b; group
    _ = _ := by rw [H]

#print axioms even_of
end Group536
