import Transport511
import Crops513
namespace Interface513
open Defect464 PeriodTable464 Literal470 FixedHeld447 CropTable465

theorem of_returns {g r rx ry : Nat} (hg : 4≤g) (hr : 2≤r)
    (main : walk (List.range (3*g+1)) (repeated (E g) r)=List.range (3*g+1))
    (hx : walk (List.range (3*g+1)) (repeated (gapWord g r (X g)) rx)=List.range (3*g+1))
    (hy : walk (List.range (3*g+1)) (repeated (gapWord g r (Y g)) ry)=List.range (3*g+1)) :
    Transport511.ReturnData g r rx ry :=
  ⟨main,Crops513.xy_crop g r hg hr main,Crops513.y_crop g r hg hr main,
    Predecessor512.suffixX g r hg (by omega) _ (by simp) main,hx,hy⟩

#print axioms of_returns
end Interface513
