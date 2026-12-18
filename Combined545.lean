import Uniform543
import OddFinite545
import UniformOdd545
namespace Combined545

def lower (g : Nat) : Nat :=
  if g=5 then EntryOdd544.value g
  else if g=7 then EntryOdd544.value g
  else if g%2=0 then Entry543.value g else EntryFamily544.value g

def previous (g : Nat) : Nat :=
  if g=5 then 377929702570971
  else if g=7 then 27027341914077605153437
  else if g%2=0 then Entry535.value g else Entry539.value g

theorem checked (g : Nat) (hg : 5≤g) (w : Almanac.Word (3*g+2))
    (hw : Almanac.IsSuperpermutation (3*g+2) w) :
    lower g ≤ w.length := by
  by_cases h5 : g=5
  · subst g
    change EntryOdd544.value 5 ≤ w.length
    rw [OddFinite545.exact17]
    exact OddFinite545.word17 w hw
  by_cases h7 : g=7
  · subst g
    change EntryOdd544.value 7 ≤ w.length
    rw [OddFinite545.exact23]
    exact OddFinite545.word23 w hw
  by_cases he : g%2=0
  · obtain ⟨h,rfl⟩ : ∃ h, g=2*h := ⟨g/2,by omega⟩
    simpa only [lower,ite_eq_right h5,ite_eq_right h7,ite_eq_left he] using Uniform543.checked h (by omega) w hw
  · obtain ⟨h,rfl⟩ : ∃ h, g=2*h+1 := ⟨g/2,by omega⟩
    simpa only [lower,ite_eq_right h5,ite_eq_right h7,ite_eq_right he] using UniformOdd545.checked h (by omega) w hw

theorem strict (g : Nat) (hg : 5≤g) : previous g < lower g := by
  by_cases h5 : g=5
  · subst g
    change 377929702570971 < EntryOdd544.value 5
    rw [OddFinite545.exact17]
    decide
  by_cases h7 : g=7
  · subst g
    change 27027341914077605153437 < EntryOdd544.value 7
    rw [OddFinite545.exact23]
    decide
  by_cases he : g%2=0
  · obtain ⟨h,rfl⟩ : ∃ h, g=2*h := ⟨g/2,by omega⟩
    simpa only [lower,previous,ite_eq_right h5,ite_eq_right h7,ite_eq_left he] using Uniform543.strictly_better h (by omega)
  · obtain ⟨h,rfl⟩ : ∃ h, g=2*h+1 := ⟨g/2,by omega⟩
    simpa only [lower,previous,ite_eq_right h5,ite_eq_right h7,ite_eq_right he] using UniformOdd545.strict h (by omega)

#print axioms checked
#print axioms strict
end Combined545
