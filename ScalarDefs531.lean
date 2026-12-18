import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega
namespace FourY531
def e (D i : ℕ) : ℕ :=
  if i=0 then 7 else if i=1 then 5 else if i=2 then 6 else
  if i<D-6 then if i%3=0 then i+5 else if i%3=1 then i+6 else i+4
  else if i=D-6 then D else if i=D-5 then 1 else if i=D-4 then D-1 else
  if i=D-3 then 0 else if i=D-2 then 3 else if i=D-1 then 4 else 2
def x (D i : ℕ) : ℕ :=
  if i=0 then D-2 else if i=1 then D-1 else if i=2 then 1
  else if i=3 then 2 else if i=4 then 0 else if i=D-1 then D
  else if i=D then D-3 else if i%3=0 then i-1
  else if i%3=1 then i-3 else i-2
def swap (i : ℕ) : ℕ :=
  if i=0 then 1 else if i=1 then 0 else if i=2 then 3 else if i=3 then 2 else i
def y (D i : ℕ) := x D (swap i)
def li (D i : ℕ) : ℕ :=
  if i=D then 0 else if i=D-1 then 2 else if i=D-2 then 1 else
  if i=D-3 then D-1 else if i=D-4 then D else i+3
def tid (D i : ℕ) : ℕ :=
  if i=D then 0 else if i=D-1 then D-1 else if i=D-2 then D else i+1
def r2 (D i : ℕ) : ℕ := if i+2<D+1 then i+2 else i+2-(D+1)
def zp (D i : ℕ) : ℕ := if i=D then D else if i<7 then D+i-7 else i-7
def left (D i : ℕ) := let j:=zp D (r2 D i)
  if j%3=1 then li D (li D j) else li D (li D (li D j))
def right (D i : ℕ) := e D (y D (y D (y D (y D (e D (tid D i))))))

end FourY531
