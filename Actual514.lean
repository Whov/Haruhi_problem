import ModelValues513
import DirectE513
import YChart513
import ChartBridge513
namespace Actual514
open FixedHeld447 Defect464 PeriodTable464 DefectChart512 Index513 ChartBridge513 ChartTransfer513 Defects513
local notation "ZZ" g => Z (3*g)
local notation "RR" g => R (3*g)
local notation "LL" g => CropGroup512.l (ZZ g) (RR g)
local notation "WW" g => (LL g)^(g-2)
local notation "AA" g => CropGroup512.a (ZZ g) (RR g)
local notation "EE" g => CropGroup512.e (ZZ g) (RR g) (WW g)

theorem e_chart (g : Nat) (hg : 4≤g) (i : Fin (3*g+1)) :
    ((EE g) i).val = Chart511.Eidx (3*g) i.val := by
  have h := ModelValues513.get_model (Crops513.e_model g hg) i
  rw [DirectE513.walk_chart g i.val _ (by simp) hg (by have := i.isLt; omega)] at h
  have hi : Chart511.Eidx (3*g) i.val ≤ 3*g := by
    unfold Chart511.Eidx
    have := i.isLt
    split_ifs <;> omega
  rw [List.getElem?_eq_getElem (by simpa using Nat.lt_succ_of_le hi),List.getElem_range] at h
  exact (Option.some.inj h).symm

theorem li_chart (g : Nat) (hg : 4≤g) (i : Fin (3*g+1)) :
    (((LL g)⁻¹) i).val = li (3*g) i.val := by
  rw [ModelValues513.long_inv_val _ (by omega),DirectE513.linv_eq _ _ (by omega) (by have := i.isLt; omega)]
  rfl

theorem a_chart (g : Nat) (hg : 4≤g) (i : Fin (3*g+1)) :
    ((AA g) i).val = YChart513.A (3*g) i.val := by
  have h := Short511.si_range (3*g) i.val (by omega) (by have := i.isLt; omega)
  rw [ModelValues513.a_short g hg i,DirectE513.linv_eq _ _ (by omega) h,
    DirectE513.linv_eq _ _ (by omega) (DirectE513.linv_range _ _ (by omega) h)]
  exact YChart513.Achart _ _ (by omega) (by have := i.isLt; omega)

theorem cx_chart (g : Nat) (hg : 4≤g) (i : Fin (3*g+1)) :
    (CX g i).val = DefectChart512.X (3*g) i.val := by
  let x : Fin (3*g+1) → Fin (3*g+1) := fun j =>
    ⟨DefectChart512.X (3*g) j.val, Nat.lt_succ_of_le (XChart513.X_range _ _ (by omega) (by have := j.isLt; omega))⟩
  have hx := check_X g x (by
    intro j
    apply Fin.ext
    rw [e_chart g hg,li_chart g hg]
    exact XChart513.Xchart _ _ (by omega) (by omega) (by have := j.isLt; omega))
  rw [hx i]

set_option maxHeartbeats 1500000 in
theorem cy_chart (g : Nat) (hg : 4≤g) (i : Fin (3*g+1)) :
    (CY g i).val = DefectChart512.Y (3*g) i.val := by
  let y : Fin (3*g+1) → Fin (3*g+1) := fun j =>
    ⟨DefectChart512.Y (3*g) j.val, by
      have hj : j.val ≤ 3*g := by have := j.isLt; omega
      have hs : swap4 j.val ≤ 3*g := by unfold swap4; split_ifs <;> omega
      exact Nat.lt_succ_of_le (XChart513.X_range _ _ (by omega) hs)⟩
  have hpoint (j : Fin (3*g+1)) :
      (EE g) (y ((AA g) j)) = (AA g) ((LL g)⁻¹ j) := by
    apply Fin.ext
    have he := e_chart g hg (y ((AA g) j))
    have ha := a_chart g hg ((LL g)⁻¹ j)
    have hl := li_chart g hg j
    rw [hl] at ha
    rw [he,ha]
    have hz : (y ((AA g) j)).val = DefectChart512.Y (3*g) (YChart513.A (3*g) j.val) := by
      dsimp only [y]
      rw [a_chart g hg j]
    rw [hz]
    exact YChart513.Ychart _ _ (by omega) (by omega) (by have := j.isLt; omega)
  have hy := check_Y g y hpoint
  exact congrArg Fin.val (hy i)

theorem of_main (g r : Nat) (hg : 4≤g) (hr : 2≤r)
    (hE : walk (List.range (3*g+1)) (repeated (E g) r)=List.range (3*g+1)) :
    Transport511.ReturnData g r (g*(2*g+1)) (3*g) :=
  of_charts g r hg hr hE (cx_chart g hg) (cy_chart g hg)

#print axioms of_main
end Actual514
