import K8.Fin
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem hT1 : ∀ k : Nat, 1 ≤ k → ∀ t : Int, 5040 * ((451:Nat):Int) + (7*((451:Nat):Int)-200) * ((k:Int) - ((769:Nat):Int)) ≤ k * t → ((2064:Nat):Int) ≤ t := by
  intro k h t ht
  push_cast at ht ⊢; have : (1:Int) ≤ k := by exact_mod_cast h
  by_contra! lt; nlinarith
end K8
