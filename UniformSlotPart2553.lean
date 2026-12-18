import UniformSlotBase553
namespace UniformSlot553
open SuperpermutationLowerBound.Refinement
set_option maxHeartbeats 2000000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
theorem case_8 (n i : ℕ) (hn : 18≤n) (hi : i≤n) (h : i=n-5) : EqCoord n i := by
  unfold EqCoord
  rewrite [h]
  have e0 : iValue n (n-5) = n-4 := by
    unfold iValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-5 = 0) by omega), if_neg (show ¬ (n-5 = 1) by omega), if_pos (show (n-5)+3 < n by omega)] <;> omega
  have e1 : cellGValue n (n-4) = n-1 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-4 = 0) by omega), if_neg (show ¬ (n-4 = 1) by omega), if_neg (show ¬ (n-4 = 2) by omega), if_pos (show (n-4)+3 ≤ n by omega)] <;> omega
  have e2 : cellGValue n (n-1) = 3 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-1 = 0) by omega), if_neg (show ¬ (n-1 = 1) by omega), if_neg (show ¬ (n-1 = 2) by omega), if_neg (show ¬ ((n-1)+3 ≤ n) by omega), if_neg (show ¬ ((n-1)+2 = n) by omega), if_pos (show (n-1)+1 = n by omega)] <;> omega
  have e3 : cellGValue n (3) = 6 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (3 = 0) by omega), if_neg (show ¬ (3 = 1) by omega), if_neg (show ¬ (3 = 2) by omega), if_pos (show (3)+3 ≤ n by omega)] <;> omega
  have e4 : cellGValue n (6) = 9 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (6 = 0) by omega), if_neg (show ¬ (6 = 1) by omega), if_neg (show ¬ (6 = 2) by omega), if_pos (show (6)+3 ≤ n by omega)] <;> omega
  have e5 : cellYValue n (n-5) = n-2 := by
    unfold cellYValue
    simp only [ite_true,ite_false,if_pos (show n-5 < n-2 by omega)] <;> omega
  have e6 : cellRhoInverseValue n (n-2) = n-3 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-2 ≤ 1) by omega), if_neg (show ¬ (n-2 = 2) by omega)] <;> omega
  have e7 : cellGValue n (n-3) = n := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-3 = 0) by omega), if_neg (show ¬ (n-3 = 1) by omega), if_neg (show ¬ (n-3 = 2) by omega), if_pos (show (n-3)+3 ≤ n by omega)] <;> omega
  have e8 : cellRhoInverseValue n (n) = n-1 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n ≤ 1) by omega), if_neg (show ¬ (n = 2) by omega)] <;> omega
  have e9 : cellGInverseValue n (6) = 3 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (6 = 0) by omega), if_neg (show ¬ (6 = 1) by omega), if_neg (show ¬ (6 = 2) by omega), if_neg (show ¬ (6 = 3) by omega), if_neg (show ¬ (6 = 4) by omega), if_neg (show ¬ (6 = 5) by omega)] <;> omega
  have e10 : cellRhoValue n (3) = 4 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (3 ≤ 1) by omega), if_pos (show 3 < n by omega)] <;> omega
  have e11 : cellGInverseValue n (4) = 2 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (4 = 0) by omega), if_neg (show ¬ (4 = 1) by omega), if_neg (show ¬ (4 = 2) by omega), if_neg (show ¬ (4 = 3) by omega), if_pos (show 4 = 4 by omega)] <;> omega
  have e12 : cellGInverseValue n (2) = n-2 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (2 = 0) by omega), if_neg (show ¬ (2 = 1) by omega), if_pos (show 2 = 2 by omega)] <;> omega
  have e13 : cellRhoValue n (n-2) = n-1 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-2 ≤ 1) by omega), if_pos (show n-2 < n by omega)] <;> omega
  have e14 : cellGInverseValue n (n-1) = n-4 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-1 = 0) by omega), if_neg (show ¬ (n-1 = 1) by omega), if_neg (show ¬ (n-1 = 2) by omega), if_neg (show ¬ (n-1 = 3) by omega), if_neg (show ¬ (n-1 = 4) by omega), if_neg (show ¬ (n-1 = 5) by omega)] <;> omega
  have e15 : cellRhoValue n (n-4) = n-3 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-4 ≤ 1) by omega), if_pos (show n-4 < n by omega)] <;> omega
  have e16 : cellRhoInverseValue n (n-3) = n-4 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-3 ≤ 1) by omega), if_neg (show ¬ (n-3 = 2) by omega)] <;> omega
  have e17 : cellRhoInverseValue n (3) = 2 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (3 ≤ 1) by omega), if_neg (show ¬ (3 = 2) by omega)] <;> omega
  have e18 : cellGValue n (2) = 4 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (2 = 0) by omega), if_neg (show ¬ (2 = 1) by omega), if_pos (show 2 = 2 by omega)] <;> omega
  have e19 : cellRhoInverseValue n (4) = 3 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (4 ≤ 1) by omega), if_neg (show ¬ (4 = 2) by omega)] <;> omega
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19] <;> omega

theorem case_9 (n i : ℕ) (hn : 18≤n) (hi : i≤n) (h : i=n-6) : EqCoord n i := by
  unfold EqCoord
  rewrite [h]
  have e0 : iValue n (n-6) = n-5 := by
    unfold iValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-6 = 0) by omega), if_neg (show ¬ (n-6 = 1) by omega), if_pos (show (n-6)+3 < n by omega)] <;> omega
  have e1 : cellGValue n (n-5) = n-2 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-5 = 0) by omega), if_neg (show ¬ (n-5 = 1) by omega), if_neg (show ¬ (n-5 = 2) by omega), if_pos (show (n-5)+3 ≤ n by omega)] <;> omega
  have e2 : cellGValue n (n-2) = 2 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-2 = 0) by omega), if_neg (show ¬ (n-2 = 1) by omega), if_neg (show ¬ (n-2 = 2) by omega), if_neg (show ¬ ((n-2)+3 ≤ n) by omega), if_pos (show (n-2)+2 = n by omega)] <;> omega
  have e3 : cellGValue n (2) = 4 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (2 = 0) by omega), if_neg (show ¬ (2 = 1) by omega), if_pos (show 2 = 2 by omega)] <;> omega
  have e4 : cellGValue n (4) = 7 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (4 = 0) by omega), if_neg (show ¬ (4 = 1) by omega), if_neg (show ¬ (4 = 2) by omega), if_pos (show (4)+3 ≤ n by omega)] <;> omega
  have e5 : cellYValue n (n-6) = n-3 := by
    unfold cellYValue
    simp only [ite_true,ite_false,if_pos (show n-6 < n-2 by omega)] <;> omega
  have e6 : cellRhoInverseValue n (n-3) = n-4 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-3 ≤ 1) by omega), if_neg (show ¬ (n-3 = 2) by omega)] <;> omega
  have e7 : cellGValue n (n-4) = n-1 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-4 = 0) by omega), if_neg (show ¬ (n-4 = 1) by omega), if_neg (show ¬ (n-4 = 2) by omega), if_pos (show (n-4)+3 ≤ n by omega)] <;> omega
  have e8 : cellRhoInverseValue n (n-1) = n-2 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-1 ≤ 1) by omega), if_neg (show ¬ (n-1 = 2) by omega)] <;> omega
  have e9 : cellGInverseValue n (4) = 2 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (4 = 0) by omega), if_neg (show ¬ (4 = 1) by omega), if_neg (show ¬ (4 = 2) by omega), if_neg (show ¬ (4 = 3) by omega), if_pos (show 4 = 4 by omega)] <;> omega
  have e10 : cellRhoValue n (2) = 3 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (2 ≤ 1) by omega), if_pos (show 2 < n by omega)] <;> omega
  have e11 : cellGInverseValue n (3) = n-1 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (3 = 0) by omega), if_neg (show ¬ (3 = 1) by omega), if_neg (show ¬ (3 = 2) by omega), if_pos (show 3 = 3 by omega)] <;> omega
  have e12 : cellGInverseValue n (n-1) = n-4 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-1 = 0) by omega), if_neg (show ¬ (n-1 = 1) by omega), if_neg (show ¬ (n-1 = 2) by omega), if_neg (show ¬ (n-1 = 3) by omega), if_neg (show ¬ (n-1 = 4) by omega), if_neg (show ¬ (n-1 = 5) by omega)] <;> omega
  have e13 : cellRhoValue n (n-4) = n-3 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-4 ≤ 1) by omega), if_pos (show n-4 < n by omega)] <;> omega
  have e14 : cellGInverseValue n (n-3) = n-6 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-3 = 0) by omega), if_neg (show ¬ (n-3 = 1) by omega), if_neg (show ¬ (n-3 = 2) by omega), if_neg (show ¬ (n-3 = 3) by omega), if_neg (show ¬ (n-3 = 4) by omega), if_neg (show ¬ (n-3 = 5) by omega)] <;> omega
  have e15 : cellRhoValue n (n-6) = n-5 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-6 ≤ 1) by omega), if_pos (show n-6 < n by omega)] <;> omega
  have e16 : cellRhoInverseValue n (n-5) = n-6 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-5 ≤ 1) by omega), if_neg (show ¬ (n-5 = 2) by omega)] <;> omega
  have e17 : cellGValue n (n-6) = n-3 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-6 = 0) by omega), if_neg (show ¬ (n-6 = 1) by omega), if_neg (show ¬ (n-6 = 2) by omega), if_pos (show (n-6)+3 ≤ n by omega)] <;> omega
  have e18 : cellGValue n (n-3) = n := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-3 = 0) by omega), if_neg (show ¬ (n-3 = 1) by omega), if_neg (show ¬ (n-3 = 2) by omega), if_pos (show (n-3)+3 ≤ n by omega)] <;> omega
  have e19 : cellRhoInverseValue n (n) = n-1 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n ≤ 1) by omega), if_neg (show ¬ (n = 2) by omega)] <;> omega
  have e20 : cellGValue n (n-1) = 3 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-1 = 0) by omega), if_neg (show ¬ (n-1 = 1) by omega), if_neg (show ¬ (n-1 = 2) by omega), if_neg (show ¬ ((n-1)+3 ≤ n) by omega), if_neg (show ¬ ((n-1)+2 = n) by omega), if_pos (show (n-1)+1 = n by omega)] <;> omega
  have e21 : cellRhoInverseValue n (3) = 2 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (3 ≤ 1) by omega), if_neg (show ¬ (3 = 2) by omega)] <;> omega
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21] <;> omega

theorem case_10 (n i : ℕ) (hn : 18≤n) (hi : i≤n) (h : i=n-7) : EqCoord n i := by
  unfold EqCoord
  rewrite [h]
  have e0 : iValue n (n-7) = n-6 := by
    unfold iValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-7 = 0) by omega), if_neg (show ¬ (n-7 = 1) by omega), if_pos (show (n-7)+3 < n by omega)] <;> omega
  have e1 : cellGValue n (n-6) = n-3 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-6 = 0) by omega), if_neg (show ¬ (n-6 = 1) by omega), if_neg (show ¬ (n-6 = 2) by omega), if_pos (show (n-6)+3 ≤ n by omega)] <;> omega
  have e2 : cellGValue n (n-3) = n := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-3 = 0) by omega), if_neg (show ¬ (n-3 = 1) by omega), if_neg (show ¬ (n-3 = 2) by omega), if_pos (show (n-3)+3 ≤ n by omega)] <;> omega
  have e3 : cellGValue n (n) = 1 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n = 0) by omega), if_neg (show ¬ (n = 1) by omega), if_neg (show ¬ (n = 2) by omega), if_neg (show ¬ ((n)+3 ≤ n) by omega), if_neg (show ¬ ((n)+2 = n) by omega), if_neg (show ¬ ((n)+1 = n) by omega)] <;> omega
  have e4 : cellGValue n (1) = 5 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (1 = 0) by omega), if_pos (show 1 = 1 by omega)] <;> omega
  have e5 : cellYValue n (n-7) = n-4 := by
    unfold cellYValue
    simp only [ite_true,ite_false,if_pos (show n-7 < n-2 by omega)] <;> omega
  have e6 : cellRhoInverseValue n (n-4) = n-5 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-4 ≤ 1) by omega), if_neg (show ¬ (n-4 = 2) by omega)] <;> omega
  have e7 : cellGValue n (n-5) = n-2 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-5 = 0) by omega), if_neg (show ¬ (n-5 = 1) by omega), if_neg (show ¬ (n-5 = 2) by omega), if_pos (show (n-5)+3 ≤ n by omega)] <;> omega
  have e8 : cellRhoInverseValue n (n-2) = n-3 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-2 ≤ 1) by omega), if_neg (show ¬ (n-2 = 2) by omega)] <;> omega
  have e9 : cellGInverseValue n (1) = n := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (1 = 0) by omega), if_pos (show 1 = 1 by omega)] <;> omega
  have e10 : cellRhoValue n (n) = 2 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n ≤ 1) by omega), if_neg (show ¬ (n < n) by omega)] <;> omega
  have e11 : cellGInverseValue n (2) = n-2 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (2 = 0) by omega), if_neg (show ¬ (2 = 1) by omega), if_pos (show 2 = 2 by omega)] <;> omega
  have e12 : cellGInverseValue n (n-2) = n-5 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-2 = 0) by omega), if_neg (show ¬ (n-2 = 1) by omega), if_neg (show ¬ (n-2 = 2) by omega), if_neg (show ¬ (n-2 = 3) by omega), if_neg (show ¬ (n-2 = 4) by omega), if_neg (show ¬ (n-2 = 5) by omega)] <;> omega
  have e13 : cellRhoValue n (n-5) = n-4 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-5 ≤ 1) by omega), if_pos (show n-5 < n by omega)] <;> omega
  have e14 : cellGInverseValue n (n-4) = n-7 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-4 = 0) by omega), if_neg (show ¬ (n-4 = 1) by omega), if_neg (show ¬ (n-4 = 2) by omega), if_neg (show ¬ (n-4 = 3) by omega), if_neg (show ¬ (n-4 = 4) by omega), if_neg (show ¬ (n-4 = 5) by omega)] <;> omega
  have e15 : cellRhoValue n (n-7) = n-6 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-7 ≤ 1) by omega), if_pos (show n-7 < n by omega)] <;> omega
  have e16 : cellRhoInverseValue n (n-6) = n-7 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-6 ≤ 1) by omega), if_neg (show ¬ (n-6 = 2) by omega)] <;> omega
  have e17 : cellGValue n (n-7) = n-4 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-7 = 0) by omega), if_neg (show ¬ (n-7 = 1) by omega), if_neg (show ¬ (n-7 = 2) by omega), if_pos (show (n-7)+3 ≤ n by omega)] <;> omega
  have e18 : cellGValue n (n-4) = n-1 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-4 = 0) by omega), if_neg (show ¬ (n-4 = 1) by omega), if_neg (show ¬ (n-4 = 2) by omega), if_pos (show (n-4)+3 ≤ n by omega)] <;> omega
  have e19 : cellRhoInverseValue n (n-1) = n-2 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-1 ≤ 1) by omega), if_neg (show ¬ (n-1 = 2) by omega)] <;> omega
  have e20 : cellGValue n (n-2) = 2 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-2 = 0) by omega), if_neg (show ¬ (n-2 = 1) by omega), if_neg (show ¬ (n-2 = 2) by omega), if_neg (show ¬ ((n-2)+3 ≤ n) by omega), if_pos (show (n-2)+2 = n by omega)] <;> omega
  have e21 : cellRhoInverseValue n (2) = n := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (2 ≤ 1) by omega), if_pos (show 2 = 2 by omega)] <;> omega
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21] <;> omega

theorem case_11 (n i : ℕ) (hn : 18≤n) (hi : i≤n) (h : i=n-8) : EqCoord n i := by
  unfold EqCoord
  rewrite [h]
  have e0 : iValue n (n-8) = n-7 := by
    unfold iValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-8 = 0) by omega), if_neg (show ¬ (n-8 = 1) by omega), if_pos (show (n-8)+3 < n by omega)] <;> omega
  have e1 : cellGValue n (n-7) = n-4 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-7 = 0) by omega), if_neg (show ¬ (n-7 = 1) by omega), if_neg (show ¬ (n-7 = 2) by omega), if_pos (show (n-7)+3 ≤ n by omega)] <;> omega
  have e2 : cellGValue n (n-4) = n-1 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-4 = 0) by omega), if_neg (show ¬ (n-4 = 1) by omega), if_neg (show ¬ (n-4 = 2) by omega), if_pos (show (n-4)+3 ≤ n by omega)] <;> omega
  have e3 : cellGValue n (n-1) = 3 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-1 = 0) by omega), if_neg (show ¬ (n-1 = 1) by omega), if_neg (show ¬ (n-1 = 2) by omega), if_neg (show ¬ ((n-1)+3 ≤ n) by omega), if_neg (show ¬ ((n-1)+2 = n) by omega), if_pos (show (n-1)+1 = n by omega)] <;> omega
  have e4 : cellGValue n (3) = 6 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (3 = 0) by omega), if_neg (show ¬ (3 = 1) by omega), if_neg (show ¬ (3 = 2) by omega), if_pos (show (3)+3 ≤ n by omega)] <;> omega
  have e5 : cellYValue n (n-8) = n-5 := by
    unfold cellYValue
    simp only [ite_true,ite_false,if_pos (show n-8 < n-2 by omega)] <;> omega
  have e6 : cellRhoInverseValue n (n-5) = n-6 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-5 ≤ 1) by omega), if_neg (show ¬ (n-5 = 2) by omega)] <;> omega
  have e7 : cellGValue n (n-6) = n-3 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-6 = 0) by omega), if_neg (show ¬ (n-6 = 1) by omega), if_neg (show ¬ (n-6 = 2) by omega), if_pos (show (n-6)+3 ≤ n by omega)] <;> omega
  have e8 : cellRhoInverseValue n (n-3) = n-4 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-3 ≤ 1) by omega), if_neg (show ¬ (n-3 = 2) by omega)] <;> omega
  have e9 : cellGInverseValue n (3) = n-1 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (3 = 0) by omega), if_neg (show ¬ (3 = 1) by omega), if_neg (show ¬ (3 = 2) by omega), if_pos (show 3 = 3 by omega)] <;> omega
  have e10 : cellRhoValue n (n-1) = n := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-1 ≤ 1) by omega), if_pos (show n-1 < n by omega)] <;> omega
  have e11 : cellGInverseValue n (n) = n-3 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n = 0) by omega), if_neg (show ¬ (n = 1) by omega), if_neg (show ¬ (n = 2) by omega), if_neg (show ¬ (n = 3) by omega), if_neg (show ¬ (n = 4) by omega), if_neg (show ¬ (n = 5) by omega)] <;> omega
  have e12 : cellGInverseValue n (n-3) = n-6 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-3 = 0) by omega), if_neg (show ¬ (n-3 = 1) by omega), if_neg (show ¬ (n-3 = 2) by omega), if_neg (show ¬ (n-3 = 3) by omega), if_neg (show ¬ (n-3 = 4) by omega), if_neg (show ¬ (n-3 = 5) by omega)] <;> omega
  have e13 : cellRhoValue n (n-6) = n-5 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-6 ≤ 1) by omega), if_pos (show n-6 < n by omega)] <;> omega
  have e14 : cellGInverseValue n (n-5) = n-8 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-5 = 0) by omega), if_neg (show ¬ (n-5 = 1) by omega), if_neg (show ¬ (n-5 = 2) by omega), if_neg (show ¬ (n-5 = 3) by omega), if_neg (show ¬ (n-5 = 4) by omega), if_neg (show ¬ (n-5 = 5) by omega)] <;> omega
  have e15 : cellRhoValue n (n-8) = n-7 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-8 ≤ 1) by omega), if_pos (show n-8 < n by omega)] <;> omega
  have e16 : cellRhoInverseValue n (n-7) = n-8 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-7 ≤ 1) by omega), if_neg (show ¬ (n-7 = 2) by omega)] <;> omega
  have e17 : cellGValue n (n-8) = n-5 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-8 = 0) by omega), if_neg (show ¬ (n-8 = 1) by omega), if_neg (show ¬ (n-8 = 2) by omega), if_pos (show (n-8)+3 ≤ n by omega)] <;> omega
  have e18 : cellGValue n (n-5) = n-2 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-5 = 0) by omega), if_neg (show ¬ (n-5 = 1) by omega), if_neg (show ¬ (n-5 = 2) by omega), if_pos (show (n-5)+3 ≤ n by omega)] <;> omega
  have e19 : cellRhoInverseValue n (n-2) = n-3 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-2 ≤ 1) by omega), if_neg (show ¬ (n-2 = 2) by omega)] <;> omega
  have e20 : cellGValue n (n-3) = n := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-3 = 0) by omega), if_neg (show ¬ (n-3 = 1) by omega), if_neg (show ¬ (n-3 = 2) by omega), if_pos (show (n-3)+3 ≤ n by omega)] <;> omega
  have e21 : cellRhoInverseValue n (n) = n-1 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n ≤ 1) by omega), if_neg (show ¬ (n = 2) by omega)] <;> omega
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21] <;> omega

end UniformSlot553
