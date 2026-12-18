import Mathlib.Tactic
namespace DefectChart512
def X (D j : Nat) : Nat :=
  if j=0 then D-2 else if j=1 then D-1 else if j=2 then 1
  else if j=3 then 2 else if j=4 then 0 else if j=D-1 then D
  else if j=D then D-3 else if j%3=0 then j-1
  else if j%3=1 then j-3 else j-2

def li (D i : Nat) : Nat :=
  if i=D then 0 else if i=D-1 then 2 else if i=D-2 then 1 else
  if i=D-3 then D-1 else if i=D-4 then D else i+3

def swap4 (j : Nat) : Nat :=
  if j=0 then 1 else if j=1 then 0 else if j=2 then 3 else if j=3 then 2 else j

def Y (D j : Nat) : Nat := X D (swap4 j)

end DefectChart512
