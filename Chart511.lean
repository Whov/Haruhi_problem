import Mathlib.Tactic
open Function
namespace Chart511

-- Shorthand for the explicit index-table candidate for the maximal pair.
def Eidx (D i : Nat) : Nat :=
  if i = 0 then 7 else if i = 1 then 5 else if i = 2 then 6 else
  if i < D-6 then
    if i%3 = 0 then i+5 else if i%3 = 1 then i+6 else i+4
  else if i = D-6 then D else if i = D-5 then 1 else
    if i = D-4 then D-1 else if i = D-3 then 0 else
    if i = D-2 then 3 else if i = D-1 then 4 else 2

theorem interior {D i : Nat} (hi : 3 ≤ i) (hD : i < D-6) :
    Eidx D i = if i%3=0 then i+5 else if i%3=1 then i+6 else i+4 := by
  simp [Eidx, show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,hD]

theorem step9 {D i : Nat} (hi : 3 ≤ i) (hf : i+9 < D-6) (hmod : i%3 ≠ 1) :
    Eidx D (Eidx D i) = i+9 := by
  rw [interior hi (by omega)]
  by_cases h : i%3 = 0
  · simp only [h,ite_true]
    rw [interior (by omega) (by omega)]
    have h2 : (i+5)%3 ≠ 0 ∧ (i+5)%3 ≠ 1 := by omega
    simp [h2.1,h2.2]
  · simp only [h,hmod,ite_false]
    rw [interior (by omega) (by omega)]
    have h2 : (i+4)%3 = 0 := by omega
    simp [h2]

theorem onek {D x k : Nat} (hx : 3 ≤ x) (hD : x+6*k < D-6) (hmod : x%3 = 1) :
    (Eidx D)^[k] x = x+6*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (by omega),interior (by omega) (by omega)]
    have hr : (x+6*k)%3=1 := by omega
    simp [hr]
    omega

theorem pairk {D x k : Nat} (hx : 3 ≤ x) (hD : x+9*k < D-6) (hmod : x%3 ≠ 1) :
    (Eidx D)^[2*k] x = x+9*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k + 1 + 1 by omega,Function.iterate_succ_apply',
      Function.iterate_succ_apply',ih (by omega)]
    rw [step9 (by omega) (by omega) (by omega)]
    omega

-- For a residue-one start, jump straight to its first right boundary.
theorem first_one {D x k : Nat} (hx : 3 ≤ x) (hmod : x%3 = 1)
    (hin : x+6*k < D-6) (hout : D-6 ≤ x+6*(k+1)) :
    (Eidx D)^[k+1] x = x+6*(k+1) := by
  rw [Function.iterate_succ_apply',onek hx hin hmod,interior (by omega) hin]
  have hr : (x+6*k)%3=1 := by omega
  simp [hr]
  omega

def jump (x : Nat) := if x%3=0 then 5 else 4

-- Each of the other two residues alternates jumps 5 and 4.
theorem first_pair {D x k : Nat} (hx : 3 ≤ x) (hmod : x%3 ≠ 1)
    (hin : x+9*k < D-6) (hout : D-6 ≤ x+9*(k+1)) :
    let z := x+9*k
    let q := jump z
    if z+q < D-6 then (Eidx D)^[2*k+2] x = z+9
    else (Eidx D)^[2*k+1] x = z+q := by
  dsimp only
  have hi : (Eidx D)^[2*k] x = x+9*k := pairk hx hin hmod
  have ha : Eidx D (x+9*k) = (x+9*k)+jump (x+9*k) := by
    rw [interior (by omega) hin]
    unfold jump
    have hm : (x+9*k)%3 ≠ 1 := by omega
    simp only [hm,ite_false]
    split <;> rfl
  split_ifs with hs
  · rw [show 2*k+2 = 2*k+1+1 by omega,Function.iterate_succ_apply',
       Function.iterate_succ_apply',hi,ha,interior (by unfold jump; split <;> omega) hs]
    unfold jump at *
    by_cases hm : (x+9*k)%3=0
    · simp only [hm,ite_true]
      have h2 : (x+9*k+5)%3 ≠ 0 ∧ (x+9*k+5)%3 ≠ 1 := by omega
      simp [h2.1,h2.2]
    · simp only [hm,ite_false]
      have h2 : (x+9*k+4)%3 = 0 := by omega
      simp [h2]
  · rw [Function.iterate_succ_apply',hi,ha]

#print axioms first_one
#print axioms first_pair
#print axioms onek
#print axioms pairk
end Chart511
