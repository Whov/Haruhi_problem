import Mathlib.Tactic
namespace WordPrice525
/-- Price transfer after discarding one endpoint tile. The density
hypothesis counts only the internal transitions, not the last tile. -/
theorem price_transfer (m : ℚ) (D : ℚ) (T L k W total chainSum : ℚ)
    (hD : 1≤D) (hL : L≤2*(k+1))
    (density : k-1≤D*W+(D-1))
    (endpoint : W-(m+6)≤total)
    (ledger : total=T*L-2*chainSum) :
    2*chainSum ≤ (T-1/(2*D))*L + (m+8) := by
  have hdp : 0<D := by linarith
  have hmul : L/2-2*D ≤ W*D := by linarith
  have hdiv := (div_le_iff₀ hdp).2 hmul
  have he : (L/2-2*D)/D = L/(2*D)-2 := by field_simp <;> ring
  rw [he] at hdiv
  have he' : (T-1/(2*D))*L = T*L-L/(2*D) := by ring
  rw [he']
  linarith

/-- The candidate prices can be evaluated without axioms for rounding
beyond ordinary rational and integer arithmetic. -/
def bound (n : ℕ) (p t : ℚ) : ℕ :=
  let L := ((n:ℚ)-2)*t-2
  let I := 2*t*((n:ℚ)-1)+4*p
  let z := (L*n.factorial-I)/((n:ℚ)*L-2*t)
  n+1+(n+2)*n.factorial-3+(-(-z.num/(z.den:ℤ))).toNat

def old (m : ℕ) : ℕ :=
  let n := 3*m+2
  let q : ℚ := 2*m*(m+1)
  let mu := ((q+m)+q-2)/2
  bound n (mu+((m:ℚ)+5)/2) (2*mu-1)

def candidate (m r : ℕ) : ℕ :=
  let n := 3*m+2
  let q : ℚ := 2*m*(m+1)
  let mu := ((q+m)+q-2)/2
  bound n (mu+((m:ℚ)+5)/2+1) (2*mu-1-1/(2*((r:ℚ)+2)))

theorem candidate15 : candidate 4 20=1401154860960 ∧ candidate 4 20=old 4+44 := by decide +kernel
theorem candidate15Interior : candidate 4 6=1401154861037 ∧ candidate 4 6=old 4+121 := by decide +kernel
theorem candidate18 : candidate 5 24=6779149503681535 ∧ candidate 5 24=old 5+28787 := by decide +kernel
theorem candidate21 : candidate 6 18=53646169306257139650 ∧ candidate 6 18=old 6+65012611 := by decide +kernel
#print axioms price_transfer
#print axioms candidate15
#print axioms candidate15Interior
#print axioms candidate18
#print axioms candidate21
end WordPrice525
