import CollisionFormula
import PaidMotif

namespace Cap25_552
open GeneralAlt.CollisionFormula
open PaidMotif SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
set_option maxRecDepth 180000
set_option maxHeartbeats 30000000
theorem hit : collision 17 (repeatedCells (cells 15 118) 3) := by
  refine ⟨(⟨3376,by decide⟩,21,2),(⟨6843,by decide⟩,0,0),?_,?_,?_,?_⟩ <;> decide +kernel
#print axioms hit
end Cap25_552
