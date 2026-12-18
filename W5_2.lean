import Chart558
namespace Chart558.W5_2
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
def a : List (Nat × Bool) := []
def b : List (Nat × Bool) := [(52,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(1,false)]
theorem lengths : count a = 0 ∧ count b = 1740 := by decide +kernel
theorem repeat_eq : ∀ i : Fin 17,
    raw 16 a (index 16 0 0 i.val) = raw 16 b (index 16 0 0 i.val) := by
  decide +kernel
#print axioms repeat_eq
end Chart558.W5_2
