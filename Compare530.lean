import Mathlib.Tactic
namespace Compare530
def c (R e : ℕ) : ℚ := (2*R-1-e:ℕ)
def p (b R e E : ℕ) : ℚ := b+3/2+(1+(E:ℚ))/(2*c R e)
def t (b R e : ℕ) : ℚ := 2*(b:ℚ)-1-1/c R e
def value (n R e E : ℕ) : ℕ :=
  let b := 2*(n/3)-1
  let p := p b R e E
  let t := t b R e
  let L := ((n:ℚ)-2)*t-2
  let I := 2*t*((n:ℚ)-1)+4*p
  n+1+(n+2)*n.factorial-3 + (let q := ((L*n.factorial-I)/((n:ℚ)*L-2*t)); (-(-q.num/(q.den:ℤ))).toNat)
theorem n19 : value 18 65 2 4 = 128405663871930711 ∧
    value 18 65 2 4 = value 18 65 1 1 + 44235 := by decide +kernel
theorem n22 : value 21 6 2 4 = 1177536880710736709028 ∧
    value 21 6 2 4 = value 21 6 1 1 + 23446316104 := by decide +kernel
theorem n25 : value 24 119 2 4 = 16157609068778348757713749 ∧
    value 24 119 2 4 = value 24 119 1 1 + 193590221748 := by decide +kernel
theorem n28 : value 27 92 2 4 = 316181706933653661238167353570 ∧
    value 27 92 2 4 = value 27 92 1 1 + 2694602423504856 := by decide +kernel

theorem large_factorial (n : ℕ) (hn : 18≤n) : 8*n^10≤n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h1 : 18*(n+1)≤19*n := by omega
    have h2 := Nat.pow_le_pow_left h1 10
    simp only [mul_pow] at h2
    have k : (19:ℕ)^10≤2*18^10 := by decide
    have h3 := Nat.mul_le_mul_right (n^10) k
    have h4 : (n+1)^10≤2*n^10 := by
      apply Nat.le_of_mul_le_mul_left (c:=18^10) _ (by decide)
      calc
        _ ≤ 19^10*n^10 := h2
        _ ≤ _ := by convert h3 using 1 <;> ring
    rw [Nat.factorial_succ]
    calc
      _ ≤ 8*(2*n^10) := Nat.mul_le_mul_left _ h4
      _ = 2*(8*n^10) := by ring
      _ ≤ 2*n.factorial := Nat.mul_le_mul_left _ ih
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
#print axioms n19
#print axioms n22
#print axioms n25
#print axioms n28
#print axioms large_factorial
end Compare530
