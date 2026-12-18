import Price558
import Stitch559

namespace Stitch559
/-- Codes 0, 1 and 2 preserve the literal pair; code 3 only marks a separator. -/
def code (A B x y : Nat) : Price558.Tile :=
  if x=A ∧ y=B then 0
  else if x+1=A ∧ y=B then 1
  else if x=A ∧ y+1=B then 2
  else 3

theorem code_separator {A B x y : Nat} (hx : x ≤ A) (hy : y ≤ B)
    (h : code A B x y = 3) : 2 ≤ A+B-(x+y) := by
  rcases unit_rectangle hx hy with ⟨_,rfl,rfl⟩ | ⟨_,ha|ha⟩ | h'
  · simp [code] at h
  · have hx' : x ≠ A := by omega
    simp [code,ha.1,ha.2,hx'] at h
  · have hy' : y ≠ B := by omega
    simp [code,ha.1,ha.2,hy'] at h
  · exact h'

theorem code_literal {A B x y : Nat} (h : code A B x y ≠ 3) :
    x=A-(if (code A B x y).val=1 then 1 else 0) ∧
    y=B-(if (code A B x y).val=2 then 1 else 0) := by
  by_cases h0 : x=A ∧ y=B
  · rw [show code A B x y = 0 by unfold code; rw [if_pos h0]]
    simpa using h0
  by_cases h1 : x+1=A ∧ y=B
  · rw [show code A B x y = 1 by unfold code; rw [if_neg h0,if_pos h1]]
    constructor <;> simp <;> omega
  by_cases h2 : x=A ∧ y+1=B
  · rw [show code A B x y = 2 by unfold code; rw [if_neg h0,if_neg h1,if_pos h2]]
    constructor <;> simp <;> omega
  · exact False.elim (h (by unfold code; rw [if_neg h0,if_neg h1,if_neg h2]))

theorem code_loss {A B x y : Nat}
    (h : code A B x y ≠ 3) :
    Price558.loss (code A B x y) = A+B-(x+y) := by
  by_cases h0 : x=A ∧ y=B
  · rw [show code A B x y = 0 by unfold code; rw [if_pos h0]]
    simp [Price558.loss,h0.1,h0.2]
  by_cases h1 : x+1=A ∧ y=B
  · rw [show code A B x y = 1 by unfold code; rw [if_neg h0,if_pos h1]]
    change 1 = A+B-(x+y)
    omega
  by_cases h2 : x=A ∧ y+1=B
  · rw [show code A B x y = 2 by unfold code; rw [if_neg h0,if_neg h1,if_pos h2]]
    change 1 = A+B-(x+y)
    omega
  · exact False.elim (h (by unfold code; rw [if_neg h0,if_neg h1,if_neg h2]))

#print axioms code_separator
#print axioms code_literal
#print axioms code_loss
end Stitch559
