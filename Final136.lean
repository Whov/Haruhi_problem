import PNumbers
import One
import Two
import Three
import Four
import FiveC
import Six
import Seven
import Eight

/-! No word of length 46,135 or less on 8 letters, from the cases by number of chains. -/
namespace Priced
open CoverToChains
theorem lower_46136
    (word : List (Fin 8)) (covers : SuperpermutationBounds.Covers word) : 46136 ≤ word.length := by
  refine lower_of_cases numbers_ok ?_ (fun F h l => caseEight numbers_ok F h l) word covers
  intro q lo hi F h l
  have : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  rcases this with hq|hq|hq|hq|hq|hq|hq
  · subst hq; exact caseOne numbers_ok F h l
  · subst hq; exact caseTwo numbers_ok F h l
  · subst hq; exact caseThree numbers_ok F h l
  · subst hq; exact caseFour numbers_ok F h l
  · subst hq; exact caseFiveC numbers_ok F h l
  · subst hq; exact caseSix numbers_ok F h l
  · subst hq; exact caseSeven numbers_ok F h l
end Priced
