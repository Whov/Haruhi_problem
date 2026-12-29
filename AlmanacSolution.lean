import AlmanacDefs
import RepeatEntry
import RepeatValues

namespace AlmanacSubmission

/-- General lower bound for every n ≥ 13, with a stronger branch at n divisible by 3. -/
theorem stronger_general_lower : GeneralThree.ThirdGeneralLower :=
  GeneralThree.checked_third_lower

end AlmanacSubmission
