import GapFast

/-!
# Tables for many words

The words are stored in groups of 8, and the groups in a tree with four branches at each node.
-/

namespace SuperpermLowerBounds.Tropic.GapA

open S GapPack GapEval

inductive T4 (α : Type) where
  | l (a : α)
  | n (a b c d : T4 α)

noncomputable def T4.get {α : Type} (t : T4 α) (i : Nat) : α :=
  T4.rec (motive := fun _ => Nat → α) (fun a _ => a)
    (fun _ _ _ _ a b c d i => ev (Nat.div i (nat_lit 4))
      (Nat.rec a (fun n _ => Nat.rec b (fun n _ => Nat.rec c (fun _ _ => d) n) n) (Nat.mod i (nat_lit 4)))) t i

/-- The packed letters, potentials and scores of 8 words, one word after the other. An entry of `h` is
`st + 128 * (len + 128 * (a + 1024 * b))`, where the letters start at the entry `a` of `c`, and the
potentials and scores (from the state `st` on) at the entry `b` of `v` and `q`. -/
structure Lf where
  h : Nat
  c : Nat
  v : Nat
  q : Nat

noncomputable def leaf (t : T4 Lf) (i : Nat) : Lf := ev (Nat.div i (nat_lit 8)) t.get

noncomputable def hd (t : T4 Lf) (i : Nat) : Nat := fldF (leaf t i).h (Nat.mod i (nat_lit 8))

noncomputable def datOf (nC RL : Nat) (t : T4 Lf) : Dat where
  nC := nC
  RL := RL
  st i := Nat.mod (hd t i) (nat_lit 128)
  len i := Nat.mod (Nat.div (hd t i) (nat_lit 128)) (nat_lit 128)
  C i := Nat.shiftRight (leaf t i).c (Nat.mul (nat_lit 40) (Nat.mod (Nat.div (hd t i) (nat_lit 16384)) (nat_lit 1024)))
  E _ := nat_lit 0
  V i := Nat.shiftLeft (Nat.shiftRight (leaf t i).v (Nat.mul (nat_lit 40) (Nat.div (hd t i) (nat_lit 16777216))))
    (Nat.mul (nat_lit 40) (Nat.mod (hd t i) (nat_lit 128)))
  Q i := Nat.shiftLeft (Nat.shiftRight (leaf t i).q (Nat.mul (nat_lit 40) (Nat.div (hd t i) (nat_lit 16777216))))
    (Nat.mul (nat_lit 40) (Nat.mod (hd t i) (nat_lit 128)))

end SuperpermLowerBounds.Tropic.GapA
