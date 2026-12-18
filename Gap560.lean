import Std
namespace Gap560

/-- Every neighboring pair has at least one gap at or below the low cap. -/
def NoDoubleHigh (lo : Nat) : List Nat → Prop
  | x :: y :: rest => (x ≤ lo ∨ y ≤ lo) ∧ NoDoubleHigh lo (y :: rest)
  | _ => True

/-- Pair the gaps. A single unpaired gap and two unit endpoint exceptions
are the only losses; the bounds do not depend on a finite-state graph. -/
theorem paired (lo M : Nat) (hLM : lo ≤ M) (gaps : List Nat)
    (bound : ∀ x ∈ gaps, x ≤ M) (low : NoDoubleHigh lo gaps) :
    2*gaps.sum ≤ (M+lo)*(gaps.length-1)+2*M := by
  match gaps with
  | [] => simp
  | [x] =>
    have hx := bound x (by simp)
    simp
    omega
  | x :: y :: xs =>
    have hx := bound x (by simp)
    have hy := bound y (by simp)
    have pair : x+y ≤ M+lo := by
      rcases low.1 with h|h <;> omega
    have tail : NoDoubleHigh lo xs := by
      cases xs with
      | nil => trivial
      | cons z zs => exact low.2.2
    have H := paired lo M hLM xs (fun z hz => bound z (by simp [hz])) tail
    simp only [List.sum_cons,List.length_cons]
    cases xs with
    | nil => simp_all; omega
    | cons z zs =>
      have hlen : (z::zs).length-1+2 = (z::zs).length+1 := by simp
      have he := congrArg (fun k => (M+lo)*k) hlen
      simp only [Nat.mul_add,Nat.mul_one] at he
      change 2*(x+(y+(z::zs).sum)) ≤ (M+lo)*((z::zs).length+1)+2*M
      rw [←hlen]
      simp only [Nat.mul_add]
      omega
termination_by gaps.length

/-- Two lost units at the endpoints recover the observed n=23 intercept. -/
theorem price23 (gaps : List Nat) (units m total : Nat)
    (num : gaps.length = units+1)
    (len : m ≤ units+gaps.sum+2)
    (cost : units ≤ total)
    (cap : ∀ x ∈ gaps, x ≤ 83)
    (adjacent : NoDoubleHigh 58 gaps) :
    2*m ≤ 143*total+170 := by
  have h := paired 58 83 (by decide) gaps cap adjacent
  rw [num] at h
  omega

#print axioms paired
#print axioms price23
end Gap560
