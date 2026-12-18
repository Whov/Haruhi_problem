import Mathlib.Tactic
namespace UniformDouble552

def packet (d r : ℕ) : List ℕ := List.replicate (r-1) d ++ [d-2]
def GuardWith (d r loss : ℕ) (xs : List ℕ) : Prop :=
  ∀ l z x, xs = l ++ List.replicate r d ++ x::z → x+loss≤d
abbrev Guard (d r : ℕ) := GuardWith d r 3
def NoDouble (d r : ℕ) (xs : List ℕ) : Prop :=
  ∀ l z, xs ≠ l ++ packet d r ++ packet d r ++ z

def carry (paid : Bool) : ℤ := if paid then 2 else 0
def crumb (d r : ℕ) (paid : Bool) : List ℕ := if paid then packet d r else []

/-- Uniform density transfer from the exclusion of two consecutive tight packets.
A full run has cap r; after r full pieces the successor loses at least three.
For interior pieces, any nonfull piece loses at least two. -/
theorem payWith (d r loss : ℕ) (hd : 3≤d) (hr : 3≤r)
    (hcost : (4*(r:ℤ)+6) ≤ (2*(r:ℤ)-1)*(loss:ℤ))
    (as : List ℕ) (h : GuardWith d r loss as) (hD : NoDouble d r as) (xs : List ℕ) :
    ∀ (f : ℕ) (pre : List ℕ) (paid : Bool), f≤r →
      as=pre++crumb d r paid++List.replicate f d++xs →
      (∀ x∈xs, x=d ∨ x+2≤d) →
      (2*(r:ℤ)-1)*(xs.sum:ℤ)+4*(f:ℤ)+carry paid ≤
        ((2*(r:ℤ)-1)*(d:ℤ)-4)*(xs.length:ℤ)+4*(r:ℤ)+2 := by
  have hrZ : (3:ℤ)≤r := by exact_mod_cast hr
  have hA : (0:ℤ)≤2*(r:ℤ)-1 := by omega
  have hloss : 0<loss := by
    by_contra! he
    have hz : loss=0 := by omega
    simp [hz] at hcost
    omega
  induction xs with
  | nil =>
    intro f pre paid hf he hs
    have hfr : (f:ℤ)≤r := by exact_mod_cast hf
    cases paid <;> simp [carry] <;> omega
  | cons x xs ih =>
    intro f pre paid hf he hs
    have hs' : ∀ z∈xs, z=d ∨ z+2≤d := fun z hz => hs z (by simp [hz])
    by_cases hx : x=d
    · subst x
      have hf' : f<r := by
        by_contra! hn
        have eq : f=r := by omega
        have hc := h (pre++crumb d r paid) xs d (by simpa [eq] using he)
        omega
      have E : as=pre++crumb d r paid++List.replicate (f+1) d++xs := by
        rw [List.replicate_add]
        simpa [List.append_assoc] using he
      have H := ih (f+1) pre paid (by omega) E hs'
      rw [Nat.cast_add,Nat.cast_one] at H
      simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
    · have hx' := (hs x (by simp)).resolve_left hx
      have hpc : carry paid≤2 := by cases paid <;> decide
      by_cases ht : f=r-1 ∧ x=d-2
      · obtain ⟨hf',hx''⟩ := ht
        subst f; subst x
        cases paid with
        | false =>
          have E : as=pre++crumb d r true++List.replicate 0 d++xs := by
            simpa [crumb,packet,List.append_assoc] using he
          have H := ih 0 pre true (by omega) E hs'
          have hd' : (2:ℕ)≤d := by omega
          have hr' : (1:ℕ)≤r := by omega
          simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
            Nat.cast_sub hd', Nat.cast_sub hr']
          rw [Nat.cast_zero,mul_zero,add_zero,show carry true=2 by rfl] at H
          rw [show carry false=0 by rfl]
          norm_num at H ⊢
          linarith
        | true =>
          exact False.elim (hD pre xs (by simpa [crumb,packet,List.append_assoc] using he))
      · have E : as=(pre++crumb d r paid++List.replicate f d++[x])++
            crumb d r false++List.replicate 0 d++xs := by simpa [crumb] using he
        have H := ih 0 _ false (by omega) E hs'
        rw [Nat.cast_zero,mul_zero,add_zero,show carry false=0 by rfl,add_zero] at H
        simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
        by_cases e : f+2≤r
        · have hfr : (f:ℤ)+2≤r := by exact_mod_cast e
          have hxZ : (x:ℤ)+2≤d := by exact_mod_cast hx'
          have hm := mul_le_mul_of_nonneg_left hxZ hA
          nlinarith only [H,hm,hfr,hpc]
        · by_cases eq : f=r
          · have hℓ := h (pre++crumb d r paid) xs x (by simpa [eq] using he)
            have hxZ : (x:ℤ)+(loss:ℤ)≤d := by exact_mod_cast hℓ
            have hm := mul_le_mul_of_nonneg_left hxZ hA
            subst f
            nlinarith only [H,hm,hpc,hcost]
          · have hz : f=r-1 := by omega
            have h3 : x+3≤d := by omega
            have hxZ : (x:ℤ)+3≤d := by exact_mod_cast h3
            have hfZ : (f:ℤ)+1≤r := by exact_mod_cast (show f+1≤r by omega)
            have hm := mul_le_mul_of_nonneg_left hxZ hA
            nlinarith only [H,hm,hfZ,hpc,hrZ]

theorem pay (d r : ℕ) (hd : 3≤d) (hr : 5≤r)
    (as : List ℕ) (h : Guard d r as) (hD : NoDouble d r as) (xs : List ℕ) :
    ∀ (f : ℕ) (pre : List ℕ) (paid : Bool), f≤r →
      as=pre++crumb d r paid++List.replicate f d++xs →
      (∀ x∈xs, x=d ∨ x+2≤d) →
      (2*(r:ℤ)-1)*(xs.sum:ℤ)+4*(f:ℤ)+carry paid ≤
        ((2*(r:ℤ)-1)*(d:ℤ)-4)*(xs.length:ℤ)+4*(r:ℤ)+2 := by
  have hrZ : (5:ℤ)≤r := by exact_mod_cast hr
  exact payWith d r 3 hd (by omega) (by push_cast; linarith) as h hD xs

#print axioms payWith
#print axioms pay
end UniformDouble552
