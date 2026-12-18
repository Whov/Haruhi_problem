import Std
namespace Chart558
def G (n i : Nat) : Nat :=
  if i = 0 then 0 else if i = 1 then n else if i = 2 then n-2
  else if i = 3 then n-1 else if i = 4 then 2 else if i = 5 then 1 else i-3
def R (n i : Nat) : Nat := if i ≤ 1 then i else if i = 2 then n else i-1
def step (n : Nat) (b : Bool) (i : Nat) : Nat := G n (if b then R n i else i)
def expand (r : Nat × Bool) : List Bool :=
  List.replicate r.1 false ++ if r.2 then [true] else []
def pow (f : Nat → Nat) : Nat → Nat → Nat
  | 0, i => i
  | k+1,i => f (pow f k i)
def raw (n : Nat) (runs : List (Nat × Bool)) (i : Nat) : Nat :=
  runs.foldr (fun r x => pow (G n) r.1 (if r.2 then step n true x else x)) i
theorem fold_false (n k i : Nat) :
    (List.replicate k false).foldr (step n) i = pow (G n) k i := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ,List.foldr_cons,ih,step,Bool.false_eq_true,if_false,pow]
theorem expand_eval (n : Nat) (rs : List (Nat × Bool)) (i : Nat) :
    (rs.flatMap expand).foldr (step n) i = raw n rs i := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,List.foldr_append,ih]
    simp only [expand,List.foldr_append,fold_false,raw,List.foldr_cons]
    cases r.2 <;> rfl

def Y (n i : Nat) : Nat := if i < n-2 then i+3 else if i = n-2 then 2 else if i = n-1 then 1 else 0
def U (n i : Nat) : Nat := if i = 0 then 1 else if i < n-2 then i+2 else if i = n-2 then 2 else if i = n-1 then n else 0
def rot (n j i : Nat) : Nat := if i < n then (i+j)%n else i
def index (n off slot i : Nat) : Nat :=
  if off = 0 then Y n (rot n slot i) else U n (rot (n-1) (off-1) (rot n slot i))

/-- Chunk length representation: each chain of b cells ends in a shortened cell. -/
def chain (b : Nat) : List (Nat × Bool) := [(b-1,true)]
def tile (g t : Nat) : List (Nat × Bool) :=
  chain (g*(2*g+1)-1-(if t=1 then 1 else 0)) ++ chain (g-1-(if t=2 then 1 else 0))
def count (rs : List (Nat × Bool)) : Nat :=
  (rs.map (fun r => r.1 + if r.2 then 1 else 0)).sum

/-- Crop at a cell boundary without comparing two long lists of bits. -/
theorem take_append_boundary {α : Type} (xs ys : List α) (a : Nat)
    (h : xs.length = a) : (xs++ys).take a = xs := by
  subst a
  simp

#print axioms expand_eval
#print axioms take_append_boundary
end Chart558
