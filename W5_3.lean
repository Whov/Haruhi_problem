import Chart558
namespace Chart558.W5_3
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
def a : List (Nat × Bool) := [(52,false)]
def b : List (Nat × Bool) := [(53,true),(2,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true),(53,true),(3,true)]
theorem lengths : count a = 52 ∧ count b = 1739 := by decide +kernel
theorem repeat_eq : ∀ i : Fin 17,
    raw 16 a (index 16 13 0 i.val) = raw 16 b (index 16 0 2 i.val) := by
  decide +kernel
#print axioms repeat_eq
end Chart558.W5_3
