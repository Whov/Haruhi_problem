import CropTable465
import PeriodTable464
import Defect464
namespace Predecessor512
open Defect464 PeriodTable464 CropTable465 FixedHeld447

theorem advance_two_from_rotated_zero (D : Nat) {α : Type} (p : List α)
    (hp : p.length=D+1) (hD : 2≤D) :
    advance p 2 = advance (p.rotate (D-1)) 0 := by
  unfold advance rotateToSeam
  simp only [List.length_rotate,hp,show D+1-1-2=D-2 by omega,
    show D+1-1-0=D by omega,List.rotate_rotate]
  have h : p.rotate (D-1+D) = p.rotate (D-2) := by
    rw [show D-1+D=p.length+(D-2) by omega, ← List.rotate_rotate,List.rotate_length]
  rw [h]

theorem longX (g : Nat) (hg : 4≤g) : longWord (3*g) ++ X g = E g := by
  have hb : 3≤g*(2*g+1) :=
    le_trans (by omega : 3≤g) (Nat.le_mul_of_pos_right _ (by omega))
  unfold X E A
  rw [show g*(2*g+1)-2=(g*(2*g+1)-3)+1 by omega,repeated_succ]
  simp only [List.append_assoc]

theorem suffixX (g r : Nat) (hg : 4≤g) (hr : 1≤r) (p : List Nat)
    (hp : p.length = 3*g+1)
    (hE : walk (List.range (3*g+1)) (repeated (E g) r) = List.range (3*g+1)) :
    (walk p (suffixWord (3*g) ++ X g ++ repeated (E g) (r-1))).rotate 2 = p := by
  have hl : longWord (3*g) = [0] ++ shortWord (3*g) := by
    unfold longWord shortWord
    rw [show 3*g-2=(3*g-3)+1 by omega,List.replicate_succ]
    rfl
  have hrs : r=(r-1)+1 := by omega
  have hw : repeated (E g) r = [0] ++ (shortWord (3*g) ++ (X g ++ repeated (E g) (r-1))) := by
    calc
      _ = E g ++ repeated (E g) (r-1) := by conv_lhs => rw [hrs,repeated_succ]
      _ = _ := by
        conv_lhs => lhs; rw [← longX g hg,hl]
        simp only [List.append_assoc]
  have he : walk p (suffixWord (3*g) ++ X g ++ repeated (E g) (r-1)) =
      walk (p.rotate (3*g-1)) (repeated (E g) r) := by
    rw [hw]
    simp only [suffixWord,List.append_assoc]
    change walk (advance p 2) _ = walk (advance (p.rotate (3*g-1)) 0) _
    rw [advance_two_from_rotated_zero _ p hp (by omega)]
  have hlen : (p.rotate (3*g-1)).length=3*g+1 := by simpa using hp
  rw [he,tab _ _ _ _ hlen hE]
  have hi : indexed (List.range (3*g+1)) (p.rotate (3*g-1)) = p.rotate (3*g-1) := by
    apply List.ext_getElem (by simp [indexed,hlen])
    intro i hi hj
    simp [indexed,List.getElem?_eq_getElem hj]
  rw [hi,List.rotate_rotate,show 3*g-1+2=p.length by omega,List.rotate_length]

#print axioms suffixX
end Predecessor512
