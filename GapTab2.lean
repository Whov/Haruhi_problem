import GapTab

/-!
# Tables for many words, with marks for the letters that lost two pieces
-/

namespace SuperpermLowerBounds.Tropic.GapA

open S GapPack GapEval

/-- The packed letters, marks, potentials and scores of 8 words, one word after the other. The word `r` has the entries
`st + 1024 * len` and `a + 2 ^ 20 * b` at the places `2 r` and `2 r + 1` of `h`. Its letters start at the entry `a` of
`c`, and its potentials, scores and marks (from the state `st` on) at the entry `b` of `v`, `q` and `e`. -/
structure Lf2 where
  h : Nat
  c : Nat
  v : Nat
  q : Nat
  e : Nat

noncomputable def leaf2 (t : T4 Lf2) (i : Nat) : Lf2 := ev (Nat.div i (nat_lit 8)) t.get

noncomputable def hdA (t : T4 Lf2) (i : Nat) : Nat := fldF (leaf2 t i).h (Nat.mul (nat_lit 2) (Nat.mod i (nat_lit 8)))

noncomputable def hdB (t : T4 Lf2) (i : Nat) : Nat :=
  fldF (leaf2 t i).h (Nat.succ (Nat.mul (nat_lit 2) (Nat.mod i (nat_lit 8))))

/-- The entries of `x` from `b` on, moved to the place `st`. -/
def atF (x b st : Nat) : Nat := Nat.shiftLeft (Nat.shiftRight x (Nat.mul (nat_lit 40) b)) (Nat.mul (nat_lit 40) st)

noncomputable def datOf2 (nC RL : Nat) (t : T4 Lf2) : Dat where
  nC := nC
  RL := RL
  st i := Nat.mod (hdA t i) (nat_lit 1024)
  len i := Nat.div (hdA t i) (nat_lit 1024)
  C i := Nat.shiftRight (leaf2 t i).c (Nat.mul (nat_lit 40) (Nat.mod (hdB t i) (nat_lit 1048576)))
  E i := atF (leaf2 t i).e (Nat.div (hdB t i) (nat_lit 1048576)) (Nat.mod (hdA t i) (nat_lit 1024))
  V i := atF (leaf2 t i).v (Nat.div (hdB t i) (nat_lit 1048576)) (Nat.mod (hdA t i) (nat_lit 1024))
  Q i := atF (leaf2 t i).q (Nat.div (hdB t i) (nat_lit 1048576)) (Nat.mod (hdA t i) (nat_lit 1024))

end SuperpermLowerBounds.Tropic.GapA
