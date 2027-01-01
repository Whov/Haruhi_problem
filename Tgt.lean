import Dead
import Stop
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem hT : ∀ k : Nat, 1 ≤ k → ∀ t : Int, 720 * ((71:Nat):Int) + (6*((71:Nat):Int)-50) * ((k:Int) - ((136:Nat):Int)) ≤ k * t → ((360:Nat):Int) ≤ t := by
  intro k h t ht; push_cast at ht ⊢; have : (1:Int) ≤ k := by exact_mod_cast h
  by_contra! lt; nlinarith
end N7
