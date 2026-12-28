import LowerBounds.TropicFast

/-! Look-up trees: the last bit of the index chooses the side. -/

namespace SuperpermLowerBounds.Tropic.GapA

open S

inductive Tr (α : Type) where
  | l (a : α)
  | n (a b : Tr α)

/-- The raw `Nat` operations and literals spare a kernel the unfolding of instances. -/
noncomputable def Tr.get {α : Type} (t : Tr α) (i : Nat) : α :=
  Tr.rec (motive := fun _ => Nat → α) (fun a _ => a)
    (fun _ _ x y i => force (Nat.div i (nat_lit 2)) (Nat.rec x (fun _ _ => y) (Nat.mod i (nat_lit 2)))) t i

end SuperpermLowerBounds.Tropic.GapA
