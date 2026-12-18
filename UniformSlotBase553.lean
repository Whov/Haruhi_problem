import SuperpermutationLowerBound.Refinement.ReturnEntries
import SuperpermutationLowerBound.Refinement.ReturnMaps
import Mathlib.Tactic
namespace UniformSlot553
open SuperpermutationLowerBound.Refinement
set_option maxHeartbeats 2000000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
def iValue (n i : ℕ) : ℕ :=
  if i=0 then 2 else if i=1 then 1 else if i+3<n then i+1
  else if i+3=n then n else if i+2=n then n-2 else if i+1=n then n-1 else 0

def EqCoord (n i : ℕ) : Prop :=
  cellGValue n (cellGValue n (cellGValue n (cellGValue n (iValue n (i))))) = cellGValue n (cellGValue n (cellRhoInverseValue n (cellGValue n (cellRhoInverseValue n (cellGValue n (cellGValue n (cellRhoInverseValue n (cellRhoValue n (cellGInverseValue n (cellRhoValue n (cellGInverseValue n (cellGInverseValue n (cellRhoValue n (cellGInverseValue n (cellGValue n (cellGValue n (cellRhoInverseValue n (cellGValue n (cellRhoInverseValue n (cellYValue n (i)))))))))))))))))))))


end UniformSlot553
