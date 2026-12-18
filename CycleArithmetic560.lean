import Std
namespace CycleArithmetic560

/-- On the progression g=6h+1, the cycle lengths are 4h+1 and 14h+3.
The exponent e realizes one forward advance on both cyclic charts if
the efficient pair acts by backward one and backward two, respectively. -/
def L (h : Nat) : Nat := 4*h+1
def M (h : Nat) : Nat := 14*h+3
def period (h : Nat) : Nat := L h * M h
def exp (h : Nat) : Nat := (period h-1)/2 + M h

theorem period_odd (h : Nat) : period h = 2*(L h*(7*h+1)+2*h)+1 := by
  unfold period M
  calc
    L h * (14*h+3) = L h * (2*(7*h+1)+1) := by congr 1; omega
    _ = 2*(L h*(7*h+1)+2*h)+1 := by
      rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm (L h) 2,Nat.mul_assoc,Nat.mul_add]
      unfold L
      omega

theorem e_small (h : Nat) : exp h + 1 = L h * (7*h+5) := by
  have hp := period_odd h
  have hd : (period h-1)/2 = L h*(7*h+1)+2*h := by omega
  have hr : L h*(7*h+5) = L h*(7*h+1) + 4*L h := by
    rw [show 7*h+5 = (7*h+1)+4 by omega,Nat.mul_add,Nat.mul_comm (L h) 4]
  unfold exp
  rw [hd,hr,show M h = 14*h+3 from rfl,show 4*L h=16*h+4 by simp [L]; omega]
  omega

theorem e_large (h : Nat) : 2*exp h + 1 = M h*(L h+2) := by
  have hp := period_odd h
  have hd : (period h-1)/2 = L h*(7*h+1)+2*h := by omega
  have hr : M h*(L h+2) = period h + 2*M h := by
    rw [Nat.mul_add,Nat.mul_comm (M h) (L h),Nat.mul_comm (M h) 2]
    rfl
  unfold exp
  rw [hd,hr,hp]
  omega

theorem residues (h : Nat) :
    (exp h+1)%L h=0 ∧ (2*exp h+1)%M h=0 := by
  rw [e_small,e_large]
  exact ⟨Nat.mul_mod_right _ _,Nat.mul_mod_right _ _⟩

#print axioms residues
end CycleArithmetic560
