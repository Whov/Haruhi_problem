import Prefix558
namespace Chart558

def digitLength (a : Nat) (b : Bool) : Nat := if b then a-1 else a
def rowCost (a : Nat) (rs : List (Nat × Bool)) : Nat :=
  (rs.map (fun r => a*r.1 + if r.2 then a-1 else 0)).sum

theorem repeatLength (a k : Nat) :
    ((List.replicate k false).map (digitLength a)).sum = a*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [List.replicate_succ,ih,digitLength,Nat.mul_succ,Nat.add_comm,Nat.mul_comm]

theorem rowCost_spec (a : Nat) (rs : List (Nat × Bool)) :
    ((rs.flatMap expand).map (digitLength a)).sum = rowCost a rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,rowCost,List.map_cons,List.sum_cons,expand,repeatLength]
    cases r.2 <;> simp [rowCost,digitLength]

def occupied (n : Nat) (bit : Bool) (off slot : Nat) : Prop :=
  off ≤ (if bit then 1 else n-3) ∧ slot < (if off=0 then n-2 else n)
instance (n : Nat) (b : Bool) (off slot : Nat) : Decidable (occupied n b off slot) :=
  by unfold occupied; infer_instance

#print axioms rowCost_spec
end Chart558
