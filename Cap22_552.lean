import CollisionFormula
import PaidMotif

namespace Cap22_552
open GeneralAlt.CollisionFormula
open PaidMotif SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
set_option maxRecDepth 180000
set_option maxHeartbeats 30000000
theorem hit : collision 14 (repeatedCells (cells 13 5) 3) := by
  refine ⟨(⟨85,by decide⟩,18,2),(⟨249,by decide⟩,0,0),?_,?_,?_,?_⟩ <;> decide +kernel
#print axioms hit
end Cap22_552
