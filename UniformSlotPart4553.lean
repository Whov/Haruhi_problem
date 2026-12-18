import UniformSlotBase553
namespace UniformSlot553
open SuperpermutationLowerBound.Refinement
set_option maxHeartbeats 2000000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
theorem case_16 (n i : ℕ) (hn : 18≤n) (hi : i≤n) (h : 3 ≤ i ∧ i + 13 ≤ n) : EqCoord n i := by
  unfold EqCoord
  have e0 : iValue n (i) = i+1 := by
    unfold iValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i = 0) by omega), if_neg (show ¬ (i = 1) by omega), if_pos (show (i)+3 < n by omega)] <;> omega
  have e1 : cellGValue n (i+1) = i+4 := by
    clear e0
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+1 = 0) by omega), if_neg (show ¬ (i+1 = 1) by omega), if_neg (show ¬ (i+1 = 2) by omega), if_pos (show (i+1)+3 ≤ n by omega)] <;> omega
  have e2 : cellGValue n (i+4) = i+7 := by
    clear e0 e1
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+4 = 0) by omega), if_neg (show ¬ (i+4 = 1) by omega), if_neg (show ¬ (i+4 = 2) by omega), if_pos (show (i+4)+3 ≤ n by omega)] <;> omega
  have e3 : cellGValue n (i+7) = i+10 := by
    clear e0 e1 e2
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+7 = 0) by omega), if_neg (show ¬ (i+7 = 1) by omega), if_neg (show ¬ (i+7 = 2) by omega), if_pos (show (i+7)+3 ≤ n by omega)] <;> omega
  have e4 : cellGValue n (i+10) = i+13 := by
    clear e0 e1 e2 e3
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+10 = 0) by omega), if_neg (show ¬ (i+10 = 1) by omega), if_neg (show ¬ (i+10 = 2) by omega), if_pos (show (i+10)+3 ≤ n by omega)] <;> omega
  have e5 : cellYValue n (i) = i+3 := by
    clear e0 e1 e2 e3 e4
    unfold cellYValue
    simp only [ite_true,ite_false,if_pos (show i < n-2 by omega)] <;> omega
  have e6 : cellRhoInverseValue n (i+3) = i+2 := by
    clear e0 e1 e2 e3 e4 e5
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+3 ≤ 1) by omega), if_neg (show ¬ (i+3 = 2) by omega)] <;> omega
  have e7 : cellGValue n (i+2) = i+5 := by
    clear e0 e1 e2 e3 e4 e5 e6
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+2 = 0) by omega), if_neg (show ¬ (i+2 = 1) by omega), if_neg (show ¬ (i+2 = 2) by omega), if_pos (show (i+2)+3 ≤ n by omega)] <;> omega
  have e8 : cellRhoInverseValue n (i+5) = i+4 := by
    clear e0 e1 e2 e3 e4 e5 e6 e7
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+5 ≤ 1) by omega), if_neg (show ¬ (i+5 = 2) by omega)] <;> omega
  have e9 : cellGInverseValue n (i+10) = i+7 := by
    clear e0 e1 e2 e3 e4 e5 e6 e7 e8
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+10 = 0) by omega), if_neg (show ¬ (i+10 = 1) by omega), if_neg (show ¬ (i+10 = 2) by omega), if_neg (show ¬ (i+10 = 3) by omega), if_neg (show ¬ (i+10 = 4) by omega), if_neg (show ¬ (i+10 = 5) by omega)] <;> omega
  have e10 : cellRhoValue n (i+7) = i+8 := by
    clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+7 ≤ 1) by omega), if_pos (show i+7 < n by omega)] <;> omega
  have e11 : cellGInverseValue n (i+8) = i+5 := by
    clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+8 = 0) by omega), if_neg (show ¬ (i+8 = 1) by omega), if_neg (show ¬ (i+8 = 2) by omega), if_neg (show ¬ (i+8 = 3) by omega), if_neg (show ¬ (i+8 = 4) by omega), if_neg (show ¬ (i+8 = 5) by omega)] <;> omega
  have e12 : cellGInverseValue n (i+5) = i+2 := by
    clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+5 = 0) by omega), if_neg (show ¬ (i+5 = 1) by omega), if_neg (show ¬ (i+5 = 2) by omega), if_neg (show ¬ (i+5 = 3) by omega), if_neg (show ¬ (i+5 = 4) by omega), if_neg (show ¬ (i+5 = 5) by omega)] <;> omega
  have e13 : cellRhoValue n (i+2) = i+3 := by
    clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+2 ≤ 1) by omega), if_pos (show i+2 < n by omega)] <;> omega
  have e14 : cellGInverseValue n (i+3) = i := by
    clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+3 = 0) by omega), if_neg (show ¬ (i+3 = 1) by omega), if_neg (show ¬ (i+3 = 2) by omega), if_neg (show ¬ (i+3 = 3) by omega), if_neg (show ¬ (i+3 = 4) by omega), if_neg (show ¬ (i+3 = 5) by omega)] <;> omega
  have e15 : cellRhoValue n (i) = i+1 := by
    clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i ≤ 1) by omega), if_pos (show i < n by omega)] <;> omega
  have e16 : cellRhoInverseValue n (i+1) = i := by
    clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+1 ≤ 1) by omega), if_neg (show ¬ (i+1 = 2) by omega)] <;> omega
  have e17 : cellGValue n (i) = i+3 := by
    clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i = 0) by omega), if_neg (show ¬ (i = 1) by omega), if_neg (show ¬ (i = 2) by omega), if_pos (show (i)+3 ≤ n by omega)] <;> omega
  have e18 : cellGValue n (i+3) = i+6 := by
    clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+3 = 0) by omega), if_neg (show ¬ (i+3 = 1) by omega), if_neg (show ¬ (i+3 = 2) by omega), if_pos (show (i+3)+3 ≤ n by omega)] <;> omega
  have e19 : cellRhoInverseValue n (i+6) = i+5 := by
    clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+6 ≤ 1) by omega), if_neg (show ¬ (i+6 = 2) by omega)] <;> omega
  have e20 : cellGValue n (i+5) = i+8 := by
    clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+5 = 0) by omega), if_neg (show ¬ (i+5 = 1) by omega), if_neg (show ¬ (i+5 = 2) by omega), if_pos (show (i+5)+3 ≤ n by omega)] <;> omega
  have e21 : cellRhoInverseValue n (i+8) = i+7 := by
    clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (i+8 ≤ 1) by omega), if_neg (show ¬ (i+8 = 2) by omega)] <;> omega
  calc
    _ = i+13 := by rw [e0,e1,e2,e3,e4]
    _ = _ := by rw [e5,e6,e7,e8,e2,e3,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e3,e4]

end UniformSlot553
