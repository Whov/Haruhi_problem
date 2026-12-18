import EvenHead565
import OddHead566

namespace Unified566
open SuperpermLowerBounds

def value (g : ℕ) : ℕ := if g%2=0 then Entry565.value g else OddEntry566.value g

def Claim : Prop :=
  ∀ g : ℕ, 8≤g → Almanac.LowerBoundAt (3*g+2) (value g)

theorem whole : Claim := by
  intro g hg
  by_cases he : g%2=0
  · obtain ⟨h,rfl⟩ : ∃ h, g=2*h := ⟨g/2,by omega⟩
    simpa only [value, if_pos (show (2*h)%2=0 by omega)] using
      EvenHead565.whole h (by omega)
  · obtain ⟨h,rfl⟩ : ∃ h, g=2*h+1 := ⟨g/2,by omega⟩
    simpa only [value, if_neg (show (2*h+1)%2≠0 by omega)] using
      OddHead566.whole h (by omega)

def fallback (g : ℕ) :=
  boundC (3*g+2) (General515.cn g) (General515.bn g) (General515.qn g)

def previous (g : ℕ) :=
  max (if g%2=0 then Entry543.value g else EntryFamily544.value g) (fallback g)

theorem strict (g : ℕ) (hg : 8≤g) : previous g < value g := by
  by_cases he : g%2=0
  · obtain ⟨h,rfl⟩ : ∃ h, g=2*h := ⟨g/2,by omega⟩
    simpa only [previous, fallback, value, if_pos (show (2*h)%2=0 by omega)] using
      EvenHead565.stronger_than_both h (by omega)
  · obtain ⟨h,rfl⟩ : ∃ h, g=2*h+1 := ⟨g/2,by omega⟩
    simpa only [previous, fallback, value, if_neg (show (2*h+1)%2≠0 by omega)] using
      OddHead566.stronger_than_both h (by omega)

#print axioms whole
#print axioms strict
end Unified566
