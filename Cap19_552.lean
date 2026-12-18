import CollisionFormula
import PaidMotif

namespace Cap19_552
open GeneralAlt.CollisionFormula
open PaidMotif SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
set_option maxRecDepth 180000
set_option maxHeartbeats 30000000
theorem hit : collision 11 (repeatedCells (cells 11 64) 2) := by
  refine ⟨(⟨17,by decide⟩,15,6),(⟨2647,by decide⟩,1,0),?_,?_,?_,?_⟩ <;> decide +kernel
#print axioms hit
end Cap19_552
