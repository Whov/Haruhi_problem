import Inverse511

namespace Phase511
open Function Period448 Assembly448 Short511 Inverse511 Geometry448

def codeA (g t : Nat) := if t=0 then 0 else if t=3*g then 1 else
  if t=3*g-1 then g+1 else if t%3=0 then 2*g+1-t/3 else g-(t-2)/3
def codeB (g t : Nat) := if t=1 then 0 else g-(t-1)/3

theorem code_chart (g t : Nat) (hg : 4≤g) (ht : t≤3*g) :
    if t%3 = 1 then codeB g t < B g 2 ∧ b g 2 (codeB g t) = t
    else codeA g t < A g 2 ∧ a g 2 (codeA g t) = t := by
  unfold codeA codeB
  have hmod := Nat.mod_lt t (by decide : 0 < 3)
  interval_cases hm : t%3 <;> simp [hm,A,B,a,b] <;> split_ifs <;> (try contradiction) <;> omega

def modOne (x m : Nat) := if x < m then x else x-m

theorem modOne_eq (x m : Nat) (h : x < m+m) : x % m = modOne x m := by
  unfold modOne
  split_ifs with h'
  · exact Nat.mod_eq_of_lt h'
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

def advanceIndex (g t : Nat) : Nat :=
  if t%3=1 then b g 2 (modOne (codeB g t + (g-2)) g)
  else a g 2 (modOne (codeA g t + (g-2)) (2*g+1))

theorem advanceIndex_eq (g t : Nat) (hg : 4≤g) (ht : t≤3*g) :
    ((f (3*g))^[g-2]) t = advanceIndex g t := by
  unfold advanceIndex
  have h := code_chart g t hg ht
  by_cases hm : t%3=1
  · rw [if_pos hm] at h ⊢
    have hb := phase (by simp [B]; omega : 0 < B g 2)
      (fun k hk => b_step g 2 k (by omega) (by decide) hk) (g-2) (codeB g t) h.1
    rw [h.2] at hb
    have he : 3*g+2-2=3*g := by omega
    simp only [he] at hb
    rw [hb]
    simp only [B,show (2:Nat) ≠ 0 by decide,ite_false,show (2:Nat) ≠ 1 by decide] at h ⊢
    rw [modOne_eq _ _ (by omega)]
  · rw [if_neg hm] at h ⊢
    have ha := phase (by simp [A] <;> omega : 0 < A g 2)
      (fun k hk => a_step g 2 k (by omega) (by decide) hk) (g-2) (codeA g t) h.1
    rw [h.2] at ha
    have he : 3*g+2-2=3*g := by omega
    simp only [he] at ha
    rw [ha]
    have hk : A g 2 = 2*g+1 := by simp [A] <;> omega
    rw [hk] at h ⊢
    rw [modOne_eq _ _ (by omega)]

#print axioms advanceIndex_eq
end Phase511
