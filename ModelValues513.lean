import Crops513
import Short511
import Inverse511
namespace ModelValues513
open FixedHeld447 Defect464 PeriodTable464 Action513 Index513 Words513 Crops513

theorem get_model {D : Nat} {w : List Nat} {e : Equiv.Perm (Fin (D+1))}
    (h : Models D w e) (i : Fin (D+1)) :
    (walk (List.range (D+1)) w)[i.val]?=some (e i).val := by
  rw [←ofFn_val,h,applyP]
  have hi : i.val<(List.ofFn (fun j : Fin (D+1) => (e j).val)).length := by
    rw [List.length_ofFn]; exact i.isLt
  rw [List.getElem?_eq_getElem hi,List.getElem_ofFn]

theorem long_val (D : Nat) (hD : 12≤D) (i : Fin (D+1)) :
    ((CropGroup512.l (Z D) (R D)) i).val = Period448.f D i.val := by
  have ha := get_model (long_model D (by omega)) i
  have h := Assembly448.iterate_long_get D 1 i.val (List.range (D+1)) (by simp) 
    (by omega) (by have := i.isLt; omega)
  have hh : (walk (List.range (D+1)) (longWord D)) =
      ((Assembly448.long D)^[1]) (List.range (D+1)) := by
    rw [Function.iterate_one,Assembly448.long_raw]
    rfl
  rw [hh,List.getElem?_eq_getElem (by
    rw [Assembly448.iterate_long_len,List.length_range]; exact i.isLt),h,
    List.getElem_range] at ha
  simpa only [Function.iterate_one] using (Option.some.inj ha).symm

theorem long_inv_val (D : Nat) (hD : 12≤D) (i : Fin (D+1)) :
    (((CropGroup512.l (Z D) (R D))⁻¹) i).val = Inverse511.fi D i.val := by
  obtain ⟨j,rfl⟩ := (CropGroup512.l (Z D) (R D)).surjective i
  rw [show (((CropGroup512.l (Z D) (R D))⁻¹) ((CropGroup512.l (Z D) (R D)) j))=j from Equiv.symm_apply_apply _ _,long_val D hD]
  exact (Assembly448.rightInv D j.val (by omega) (by have := j.isLt; omega)).symm

theorem a_val (g : Nat) (hg : 4≤g) (i : Fin (3*g+1)) :
    ((CropGroup512.a (Z (3*g)) (R (3*g))) i).val =
      Short511.pi (3*g) (g*(2*g+1)-2) i.val := by
  have he := get_model (a_model g hg) i
  unfold A at he
  rw [Short511.piece_get _ _ _ _ (by simp) (by omega) (by have := i.isLt; omega)] at he
  rw [List.getElem?_eq_getElem (by
    rw [List.length_range]
    have := Short511.pi_range (3*g) (g*(2*g+1)-2) i.val (by omega) (by have := i.isLt; omega)
    omega),List.getElem_range] at he
  exact (Option.some.inj he).symm

theorem a_short (g : Nat) (hg : 4≤g) (i : Fin (3*g+1)) :
    ((CropGroup512.a (Z (3*g)) (R (3*g))) i).val =
      Inverse511.fi (3*g) (Inverse511.fi (3*g) (Short511.si (3*g) i.val)) := by
  rw [a_val g hg i,Short511.pi,Inverse511.near_return g _ hg
    (Short511.si_range (3*g) i.val (by omega) (by have := i.isLt; omega))]

theorem e_val (g : Nat) (hg : 4≤g) (i : Fin (3*g+1)) :
    ((CropGroup512.e (Z (3*g)) (R (3*g))
        ((CropGroup512.l (Z (3*g)) (R (3*g)))^(g-2))) i).val =
      Short511.pi (3*g) (g*(2*g+1)-2) (Short511.pi (3*g) (g-2) i.val) := by
  have he := get_model (e_model g hg) i
  have hr := Short511.pair_get g i.val (List.range (3*g+1)) (by simp) hg
    (by have := i.isLt; omega)
  rw [hr,List.getElem?_eq_getElem (by
    rw [List.length_range]
    have h := Short511.pi_range (3*g) (g-2) i.val (by omega) (by have := i.isLt; omega)
    have := Short511.pi_range (3*g) (g*(2*g+1)-2) _ (by omega) h
    omega),List.getElem_range] at he
  exact (Option.some.inj he).symm

#print axioms e_val
#print axioms a_short
#print axioms long_inv_val
#print axioms a_val
end ModelValues513
