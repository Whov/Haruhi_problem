import FourSwap512
import CropGroup512
namespace Index513
open FourSwap512

def R (D : Nat) : Equiv.Perm (Fin (D+1)) where
  toFun i := ⟨if i.val=D then 0 else i.val+1, by have := i.isLt; split_ifs <;> omega⟩
  invFun i := ⟨if i.val=0 then D else i.val-1, by have := i.isLt; split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext
    have := i.isLt
    dsimp only
    split_ifs <;> (try omega) <;> (simp_all <;> omega)
  right_inv i := by
    apply Fin.ext
    have := i.isLt
    dsimp only
    split_ifs <;> (try omega) <;> (simp_all <;> omega)

def Z (D : Nat) : Equiv.Perm (Fin (D+1)) where
  toFun i := ⟨z D i.val, by have := i.isLt; unfold z; split_ifs <;> omega⟩
  invFun i := ⟨zi D i.val, by have := i.isLt; unfold zi; split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext
    have := i.isLt
    change zi D (z D i.val) = i.val
    unfold z zi
    split_ifs <;> (try omega) <;> (simp_all <;> omega)
  right_inv i := by
    apply Fin.ext
    have := i.isLt
    change z D (zi D i.val) = i.val
    unfold z zi
    split_ifs <;> (try omega) <;> (simp_all <;> omega)

theorem rm_val (D : Nat) (hD : 4≤D) (i : Fin (D+1)) :
    (((R D)⁻¹*(R D)⁻¹) i).val = rm D i.val := by
  change (if (if i.val=0 then D else i.val-1)=0 then D
    else (if i.val=0 then D else i.val-1)-1) = rm D i.val
  unfold rm
  have := i.isLt
  split_ifs <;> omega

theorem rp_val (D : Nat) (hD : 4≤D) (i : Fin (D+1)) :
    ((R D*R D) i).val = rp D i.val := by
  change (if (if i.val=D then 0 else i.val+1)=D then 0
    else (if i.val=D then 0 else i.val+1)+1) = rp D i.val
  unfold rp
  have := i.isLt
  split_ifs <;> omega

theorem q_val (D : Nat) (hD : 4≤D) (i : Fin (D+1)) :
    ((CropGroup512.q (Z D) (R D)) i).val = q D i.val := by
  let t := ((R D*R D) i)
  change z D ((((R D)⁻¹*(R D)⁻¹) ((Z D)⁻¹ t)).val) = q D i.val
  rw [rm_val D hD]
  change z D (rm D (zi D t.val)) = q D i.val
  rw [show t.val=rp D i.val from rp_val D hD i]
  rfl

theorem Q_involution (D : Nat) (hD : 4≤D) :
    CropGroup512.q (Z D) (R D) * CropGroup512.q (Z D) (R D) = 1 := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  change ((CropGroup512.q (Z D) (R D))
    ((CropGroup512.q (Z D) (R D)) i)).val = i.val
  rw [q_val D hD,q_val D hD]
  exact q_sq D i.val hD (by have := i.isLt; omega)

#print axioms Q_involution
end Index513
