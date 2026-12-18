import Chart558
namespace Chart558.W6_6
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
def a : List (Nat × Bool) := [(75,false)]
def b : List (Nat × Bool) := [(75,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(4,true),(76,true),(3,true)]
theorem lengths : count a = 75 ∧ count b = 1556 := by decide +kernel
theorem repeat_eq : ∀ i : Fin 20,
    raw 19 a (index 19 0 0 i.val) = raw 19 b (index 19 1 4 i.val) := by
  decide +kernel
#print axioms repeat_eq
end Chart558.W6_6
