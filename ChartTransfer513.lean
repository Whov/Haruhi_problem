import Defects513
import YOrders513
namespace ChartTransfer513
open Function FixedHeld447 Defect464 PeriodTable464 DefectChart512 Defects513

theorem pow_val {D : Nat} (e : Equiv.Perm (Fin (D+1))) (f : Nat → Nat)
    (h : ∀ j, (e j).val=f j.val) (m : Nat) (i : Fin (D+1)) :
    ((e^m) i).val=(f^[m]) i.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [pow_succ',Function.iterate_succ_apply']
      change (e ((e^m) i)).val = f ((f^[m]) i.val)
      rw [h,ih]

theorem of_charts (g r : Nat) (hg : 4≤g) (hr : 2≤r)
    (main : walk (List.range (3*g+1)) (repeated (E g) r)=List.range (3*g+1))
    (cx : ∀ i, ((CX g) i).val = DefectChart512.X (3*g) i.val)
    (cy : ∀ i, ((CY g) i).val = DefectChart512.Y (3*g) i.val) :
    Transport511.ReturnData g r (g*(2*g+1)) (3*g) := by
  apply of_orders hg hr main
  · apply Equiv.ext
    intro i
    apply Fin.ext
    rw [pow_val _ _ cx]
    exact Orders513.X_order g i.val hg (by have := i.isLt; omega)
  · apply Equiv.ext
    intro i
    apply Fin.ext
    rw [pow_val _ _ cy]
    exact YOrders513.Y_order g i.val hg (by have := i.isLt; omega)

#print axioms of_charts
end ChartTransfer513
