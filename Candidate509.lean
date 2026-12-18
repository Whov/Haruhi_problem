import Window509
import LowerBounds.TheoremC
namespace Candidate509
open Window482 Grammar483 Window509 SuperpermLowerBounds

def s23 : Tariff := ⟨10667,1173243,21334,23,47833046736⟩
def s26 : Tariff := ⟨3863,548385,7726,26,8137903964⟩

theorem rates23 : Rates s23 := by
  unfold Rates
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,by decide⟩
  intro sh ex; cases sh <;> cases ex <;> decide

theorem rates26 : Rates s26 := by
  unfold Rates
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,by decide⟩
  intro sh ex; cases sh <;> cases ex <;> decide

theorem fit23 : Fits s23 170 := by unfold Fits; decide +kernel
theorem fit26 : Fits s26 194 := by unfold Fits; decide +kernel
theorem cond23 : ConditionsC 23 21334 (1173243*170) 1173243 := by constructor <;> decide
theorem cond26 : ConditionsC 26 7726 (548385*194) 548385 := by constructor <;> decide

-- Only the arithmetic target; no covering-word claim here.
theorem target23 : boundC 23 21334 (1173243*170) 1173243 = 27027341914077561385521 := by decide +kernel
theorem target26 : boundC 26 7726 (548385*194) 548385 = 419425286517632547977746180 := by decide +kernel
#print axioms target23
#print axioms target26
end Candidate509
