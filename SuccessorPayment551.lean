import Mathlib.Tactic
namespace SuccessorPayment551

/-- A maximal run of r full pieces can only be followed by a piece
with at least three units of loss. -/
def Guard (d r : ℕ) (as : List ℕ) : Prop :=
  ∀ pre post x, as = pre ++ List.replicate r d ++ x::post → x+3≤d

theorem core (d r : ℕ) (hr : 2≤r) (as : List ℕ) (h : Guard d r as) (xs : List ℕ) :
    ∀ (f : ℕ) (pre : List ℕ), f≤r → as=pre++List.replicate f d++xs →
    (∀ x∈xs, x=d ∨ x+2≤d) →
    (r:ℤ)*(xs.sum:ℤ)+2*(f:ℤ) ≤ ((r:ℤ)*d-2)*(xs.length:ℤ)+2*(r:ℤ) := by
  have hrZ : (2:ℤ)≤r := by exact_mod_cast hr
  induction xs with
  | nil =>
    intro f pre hf he hs
    have hfr : (f:ℤ)≤r := by exact_mod_cast hf
    simp
    linarith
  | cons x xs ih =>
    intro f pre hf he hs
    have hs' : ∀ z∈xs, z=d ∨ z+2≤d := fun z hz => hs z (by simp [hz])
    by_cases hx : x=d
    · subst x
      have hf' : f<r := by
        by_contra! hn
        have e : f=r := by omega
        have hz := h pre xs d (by rwa [←e])
        omega
      have E : as=pre++List.replicate (f+1) d++xs := by
        rw [List.replicate_add]
        simpa [List.append_assoc] using he
      have H := ih (f+1) pre (by omega) E hs'
      rw [Nat.cast_add,Nat.cast_one] at H
      simp only [List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
      linarith
    · have hx' := (hs x (by simp)).resolve_left hx
      have H := ih 0 (pre++List.replicate f d++[x]) (by omega) (by simpa using he) hs'
      simp only [Int.natCast_zero,mul_zero,add_zero] at H
      simp only [List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
      by_cases e : f=r
      · have ha := h pre xs x (by rwa [←e])
        have haZ : (x:ℤ)+3≤d := by exact_mod_cast ha
        have hm := mul_le_mul_of_nonneg_left haZ (show (0:ℤ)≤r by positivity)
        subst f
        nlinarith only [H,hm,hrZ]
      · have hfr : (f:ℤ)+1≤r := by exact_mod_cast (show f+1≤r by omega)
        have hxZ : (x:ℤ)+2≤d := by exact_mod_cast hx'
        have hm := mul_le_mul_of_nonneg_left hxZ (show (0:ℤ)≤r by positivity)
        nlinarith only [H,hm,hfr]

#print axioms core
end SuccessorPayment551
