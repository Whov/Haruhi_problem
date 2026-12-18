import Index513
import Predecessor512
namespace Action513
open Index513 Defect464 FixedHeld447

def applyP {D : Nat} {α : Type} (p : Fin (D+1) → α) (e : Equiv.Perm (Fin (D+1))) : List α :=
  List.ofFn (fun i => p (e i))

theorem adv0 {α : Type} (D : Nat) (hD : 4≤D) (p : Fin (D+1) → α) :
    advance (List.ofFn p) 0 = applyP p (Z D) := by
  rw [List.ofFn_succ',List.concat_eq_append,Defect464.adv_zero]
  unfold applyP
  rw [List.ofFn_succ',List.concat_eq_append]
  have hlast : Z D (Fin.last D) = Fin.last D := by
    apply Fin.ext
    change FourSwap512.z D D = D
    simp [FourSwap512.z]
  rw [hlast]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj hk
  simp only [List.getElem_rotate,List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp only [List.length_ofFn,Fin.val_castSucc]
  change (j+1)%D = FourSwap512.z D j
  have hjD : j<D := by simpa using hj
  unfold FourSwap512.z
  by_cases h : j=D-1
  · rw [if_neg (by omega),if_pos h,show j+1=D by omega,Nat.mod_self]
  · rw [if_neg (by omega),if_neg h,Nat.mod_eq_of_lt (by omega)]

theorem rotate2neg {α : Type} (D : Nat) (hD : 4≤D) (p : Fin (D+1) → α) :
    (List.ofFn p).rotate (D-1) = applyP p ((R D)⁻¹*(R D)⁻¹) := by
  apply List.ext_getElem (by simp [applyP])
  intro j hj hk
  simp only [List.getElem_rotate,applyP,List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp only [List.length_ofFn]
  rw [rm_val D hD]
  change (j+(D-1))%(D+1)=FourSwap512.rm D j
  have hjD : j<D+1 := by simpa using hj
  unfold FourSwap512.rm
  by_cases h : j<2
  · rw [if_pos h,Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg h,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem adv2 {α : Type} (D : Nat) (hD : 4≤D) (p : Fin (D+1) → α) :
    advance (List.ofFn p) 2 = applyP p ((R D)⁻¹*(R D)⁻¹*Z D) := by
  rw [Predecessor512.advance_two_from_rotated_zero D (List.ofFn p) (by simp) (by omega),
    rotate2neg D hD,applyP,adv0 D hD]
  rfl

theorem rotate4neg {α : Type} (D : Nat) (hD : 4≤D) (p : Fin (D+1) → α) :
    (List.ofFn p).rotate (D-3) = applyP p ((R D)⁻¹*(R D)⁻¹*(R D)⁻¹*(R D)⁻¹) := by
  have hh : (List.ofFn p).rotate (D-3) = ((List.ofFn p).rotate (D-1)).rotate (D-1) := by
    rw [List.rotate_rotate,show D-1+(D-1)=(List.ofFn p).length+(D-3) by simp; omega,
      ←List.rotate_rotate,List.rotate_length]
  rw [hh,rotate2neg D hD,applyP,rotate2neg D hD]
  rfl

#print axioms adv0
#print axioms adv2
#print axioms rotate4neg
end Action513
