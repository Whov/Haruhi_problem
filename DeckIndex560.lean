import CycleMap560
import CycleArithmetic560
namespace DeckIndex560
open CycleArithmetic560

/-- Explicit forward chart of the cycle supported on residues 4 and 8 mod 9. -/
def smallDeck (j : Nat) := 9*(j/2)+(if j%2=0 then 4 else 8)

/-- The four interior rows of each nine-letter slab of the larger cycle. -/
def delta (o : Nat) := if o=0 then 5 else if o=1 then 7 else if o=2 then 10 else 11

def largeDeck (h j : Nat) :=
  if j=0 then 1 else if j≤6*h then 3*(j+1) else if j=6*h+1 then 3
  else if j<14*h+2 then
    let k := j-(6*h+2)
    9*(k/4)+delta (k%4)
  else 2

theorem small_next (h j : Nat) (hh : 1≤h) (hj : j < L h) :
    CycleMap560.B (18*h+4) (smallDeck j) = smallDeck ((j+1)%L h) := by
  have hj' : j≤4*h := by unfold L at hj; omega
  by_cases endp : j=4*h
  · subst j
    have hdiv : (4*h)/2 = 2*h := by omega
    have hmod : (4*h)%2=0 := by omega
    rw [show 4*h+1=L h from rfl,Nat.mod_self]
    simp (disch := omega) [smallDeck,hdiv,hmod,CycleMap560.B] <;> (first | omega | (split <;> omega))
  rw [Nat.mod_eq_of_lt (by unfold L; omega : j+1<L h)]
  by_cases he : j%2=0
  · have hs : (j+1)%2=1 := by omega
    have hd : (j+1)/2=j/2 := by omega
    simp (disch := omega) [smallDeck,he,hs,hd,CycleMap560.B] <;> (first | omega | (split <;> omega))
  · have hs : (j+1)%2=0 := by omega
    have hd : (j+1)/2=j/2+1 := by omega
    simp (disch := omega) [smallDeck,he,hs,hd,CycleMap560.B] <;> (first | omega | (split <;> omega))

#print axioms small_next
end DeckIndex560
