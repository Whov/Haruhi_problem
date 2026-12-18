import Mathlib.Tactic
namespace Returns525
def gi (n i : ℕ) : ℕ :=
 if i=0 then 0 else if i=1 then n else if i=2 then n-2 else if i=3 then n-1
 else if i=4 then 2 else if i=5 then 1 else i-3
def rho (n i : ℕ) : ℕ := if i≤1 then i else if i<n then i+1 else 2
def M (m : ℕ) := 2*m*m+3*m
def Q (m : ℕ) := 2*m*(m+1)
def iter (f : ℕ→ℕ) : ℕ→ℕ→ℕ | 0,i=>i | k+1,i=>iter f k (f i)
def A (m i : ℕ) : ℕ :=
  let n := 3*m+2
  rho n (iter (gi n) (m+3) (rho n (iter (gi n) 2 i)))
def returns (m r : ℕ) : Prop := ∀ i : Fin (3*m+3), iter (A m) r i.val = i.val
instance (m r : ℕ) : Decidable (returns m r) := by unfold returns; infer_instance
set_option maxRecDepth 180000
set_option maxHeartbeats 12000000
theorem cap15 : returns 4 20 := by decide +kernel
theorem cap18 : returns 5 24 := by decide +kernel
theorem cap21 : returns 6 18 := by decide +kernel
theorem cap24 : returns 7 68 := by decide +kernel
theorem cap27 : returns 8 35 := by decide +kernel
#print axioms cap15
#print axioms cap18
#print axioms cap21
#print axioms cap24
#print axioms cap27
end Returns525
