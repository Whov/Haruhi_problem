import Mathlib.Tactic
namespace ZeroLedger525

/-- Streak counters are zero-based and increase along a repeated A or S tile. -/
inductive Node where
  | H | Z | A (i : ℕ) | S | C | B
  deriving DecidableEq

def rank (a : ℕ) : Node → ℕ
  | .H => 0
  | .Z => 1
  | .A i => 2+i
  | .S => 0
  | .C | .B => 2+a

def valid (a : ℕ) : Node → Prop
  | .A i => i<a
  | _ => True

inductive ZeroEdge : Node → Node → Prop where
  | hz : ZeroEdge .H .Z
  | hb : ZeroEdge .H .B
  | za {i} : ZeroEdge .Z (.A i)
  | zc : ZeroEdge .Z .C
  | aa {i} : ZeroEdge (.A i) (.A (i+1))
  | sa {i} : ZeroEdge .S (.A i)
  | ac {i} : ZeroEdge (.A i) .C
  | sc : ZeroEdge .S .C

theorem rank_le {a x} (h : valid a x) : rank a x≤2+a := by
  cases x <;> simp [valid,rank] at * <;> omega

theorem rank_lt {a x y} (h : ZeroEdge x y) (hx : valid a x)
    (hy : valid a y) : rank a x < rank a y := by
  cases h <;> simp [valid,rank] at * <;> omega

def cost (w : Node → Node → ℕ) (prev : Node) : List Node → ℕ
  | [] => 0
  | x::xs => w prev x + cost w x xs

def lastNode (prev : Node) : List Node → Node
  | [] => prev
  | x::xs => lastNode x xs

def admissible (a : ℕ) (w : Node→Node→ℕ) (prev : Node) : List Node → Prop
  | [] => True
  | x::xs => valid a x ∧ (w prev x=0 → ZeroEdge prev x) ∧ admissible a w x xs

theorem edge_charge {a : ℕ} {w : Node→Node→ℕ} {x y : Node}
    (hx : valid a x) (hy : valid a y) (hz : w x y=0 → ZeroEdge x y) :
    1+rank a x ≤ (a+3)*w x y + rank a y := by
  by_cases hw : w x y=0
  · have h := rank_lt (hz hw) hx hy
    simp [hw]; omega
  · have h := rank_le hx
    have hh := Nat.mul_le_mul_left (a+3) (show 1≤w x y by omega)
    simp only [Nat.mul_one] at hh
    omega

theorem path_charge {a : ℕ} {w : Node→Node→ℕ} {prev : Node} (rest : List Node)
    (hx : valid a prev) (hs : admissible a w prev rest) :
    rest.length + rank a prev ≤
      (a+3)*cost w prev rest + rank a (lastNode prev rest) := by
  induction rest generalizing prev with
  | nil => simp [cost,lastNode]
  | cons x xs ih =>
    obtain ⟨hy,hz,ht⟩ := hs
    have e := edge_charge hx hy hz
    have dd := ih hy ht
    simp only [List.length_cons,cost,lastNode,Nat.mul_add]
    omega

theorem last_valid {a : ℕ} {w : Node→Node→ℕ} {prev : Node} {rest : List Node}
    (hx : valid a prev) (hs : admissible a w prev rest) :
    valid a (lastNode prev rest) := by
  induction rest generalizing prev with
  | nil => exact hx
  | cons x xs ih => exact ih hs.1 hs.2.2

/-- A paid transition is necessary at a uniform positive density. -/
theorem paid_density {a : ℕ} {w : Node→Node→ℕ} {prev : Node} (rest : List Node)
    (hx : valid a prev) (hs : admissible a w prev rest) :
    rest.length ≤ (a+3)*cost w prev rest + (a+2) := by
  have e := path_charge rest hx hs
  have hd := rank_le (last_valid hx hs)
  omega
#print axioms rank_lt
#print axioms paid_density
end ZeroLedger525
