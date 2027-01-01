import Dead
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem hT1 : ∀ k : Nat, k = 1 → ∀ t : Int, 720 * ((75:Nat):Int) + (6*((75:Nat):Int)-50) * ((k:Int) - ((135:Nat):Int)) ≤ k * t → ((400:Nat):Int) ≤ t := by
  intro k h t ht; subst h; push_cast at ht ⊢; linarith
theorem hT2 : ∀ k : Nat, 2 ≤ k → ∀ t : Int, 720 * ((75:Nat):Int) + (6*((75:Nat):Int)-50) * ((k:Int) - ((135:Nat):Int)) ≤ k * t → ((400:Nat):Int) ≤ t := by
  intro k h t ht; push_cast at ht ⊢; have : (2:Int) ≤ k := by exact_mod_cast h
  by_contra! lt; nlinarith
end N7
