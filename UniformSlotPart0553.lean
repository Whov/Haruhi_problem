import UniformSlotBase553
namespace UniformSlot553
open SuperpermutationLowerBound.Refinement
set_option maxHeartbeats 2000000
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
theorem case_0 (n i : ℕ) (hn : 18≤n) (hi : i≤n) (h : i=0) : EqCoord n i := by
  unfold EqCoord
  rewrite [h]
  have e0 : iValue n (0) = 2 := by
    unfold iValue
    simp only [ite_true,ite_false,if_pos (show 0 = 0 by omega)] <;> omega
  have e1 : cellGValue n (2) = 4 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (2 = 0) by omega), if_neg (show ¬ (2 = 1) by omega), if_pos (show 2 = 2 by omega)] <;> omega
  have e2 : cellGValue n (4) = 7 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (4 = 0) by omega), if_neg (show ¬ (4 = 1) by omega), if_neg (show ¬ (4 = 2) by omega), if_pos (show (4)+3 ≤ n by omega)] <;> omega
  have e3 : cellGValue n (7) = 10 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (7 = 0) by omega), if_neg (show ¬ (7 = 1) by omega), if_neg (show ¬ (7 = 2) by omega), if_pos (show (7)+3 ≤ n by omega)] <;> omega
  have e4 : cellGValue n (10) = 13 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (10 = 0) by omega), if_neg (show ¬ (10 = 1) by omega), if_neg (show ¬ (10 = 2) by omega), if_pos (show (10)+3 ≤ n by omega)] <;> omega
  have e5 : cellYValue n (0) = 3 := by
    unfold cellYValue
    simp only [ite_true,ite_false,if_pos (show 0 < n-2 by omega)] <;> omega
  have e6 : cellRhoInverseValue n (3) = 2 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (3 ≤ 1) by omega), if_neg (show ¬ (3 = 2) by omega)] <;> omega
  have e7 : cellRhoInverseValue n (4) = 3 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (4 ≤ 1) by omega), if_neg (show ¬ (4 = 2) by omega)] <;> omega
  have e8 : cellGValue n (3) = 6 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (3 = 0) by omega), if_neg (show ¬ (3 = 1) by omega), if_neg (show ¬ (3 = 2) by omega), if_pos (show (3)+3 ≤ n by omega)] <;> omega
  have e9 : cellGValue n (6) = 9 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (6 = 0) by omega), if_neg (show ¬ (6 = 1) by omega), if_neg (show ¬ (6 = 2) by omega), if_pos (show (6)+3 ≤ n by omega)] <;> omega
  have e10 : cellGInverseValue n (9) = 6 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (9 = 0) by omega), if_neg (show ¬ (9 = 1) by omega), if_neg (show ¬ (9 = 2) by omega), if_neg (show ¬ (9 = 3) by omega), if_neg (show ¬ (9 = 4) by omega), if_neg (show ¬ (9 = 5) by omega)] <;> omega
  have e11 : cellRhoValue n (6) = 7 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (6 ≤ 1) by omega), if_pos (show 6 < n by omega)] <;> omega
  have e12 : cellGInverseValue n (7) = 4 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (7 = 0) by omega), if_neg (show ¬ (7 = 1) by omega), if_neg (show ¬ (7 = 2) by omega), if_neg (show ¬ (7 = 3) by omega), if_neg (show ¬ (7 = 4) by omega), if_neg (show ¬ (7 = 5) by omega)] <;> omega
  have e13 : cellGInverseValue n (4) = 2 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (4 = 0) by omega), if_neg (show ¬ (4 = 1) by omega), if_neg (show ¬ (4 = 2) by omega), if_neg (show ¬ (4 = 3) by omega), if_pos (show 4 = 4 by omega)] <;> omega
  have e14 : cellRhoValue n (2) = 3 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (2 ≤ 1) by omega), if_pos (show 2 < n by omega)] <;> omega
  have e15 : cellGInverseValue n (3) = n-1 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (3 = 0) by omega), if_neg (show ¬ (3 = 1) by omega), if_neg (show ¬ (3 = 2) by omega), if_pos (show 3 = 3 by omega)] <;> omega
  have e16 : cellRhoValue n (n-1) = n := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-1 ≤ 1) by omega), if_pos (show n-1 < n by omega)] <;> omega
  have e17 : cellRhoInverseValue n (n) = n-1 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n ≤ 1) by omega), if_neg (show ¬ (n = 2) by omega)] <;> omega
  have e18 : cellGValue n (n-1) = 3 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n-1 = 0) by omega), if_neg (show ¬ (n-1 = 1) by omega), if_neg (show ¬ (n-1 = 2) by omega), if_neg (show ¬ ((n-1)+3 ≤ n) by omega), if_neg (show ¬ ((n-1)+2 = n) by omega), if_pos (show (n-1)+1 = n by omega)] <;> omega
  have e19 : cellRhoInverseValue n (6) = 5 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (6 ≤ 1) by omega), if_neg (show ¬ (6 = 2) by omega)] <;> omega
  have e20 : cellGValue n (5) = 8 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (5 = 0) by omega), if_neg (show ¬ (5 = 1) by omega), if_neg (show ¬ (5 = 2) by omega), if_pos (show (5)+3 ≤ n by omega)] <;> omega
  have e21 : cellRhoInverseValue n (8) = 7 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (8 ≤ 1) by omega), if_neg (show ¬ (8 = 2) by omega)] <;> omega
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21] <;> omega

theorem case_1 (n i : ℕ) (hn : 18≤n) (hi : i≤n) (h : i=1) : EqCoord n i := by
  unfold EqCoord
  rewrite [h]
  have e0 : iValue n (1) = 1 := by
    unfold iValue
    simp only [ite_true,ite_false,if_neg (show ¬ (1 = 0) by omega), if_pos (show 1 = 1 by omega)] <;> omega
  have e1 : cellGValue n (1) = 5 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (1 = 0) by omega), if_pos (show 1 = 1 by omega)] <;> omega
  have e2 : cellGValue n (5) = 8 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (5 = 0) by omega), if_neg (show ¬ (5 = 1) by omega), if_neg (show ¬ (5 = 2) by omega), if_pos (show (5)+3 ≤ n by omega)] <;> omega
  have e3 : cellGValue n (8) = 11 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (8 = 0) by omega), if_neg (show ¬ (8 = 1) by omega), if_neg (show ¬ (8 = 2) by omega), if_pos (show (8)+3 ≤ n by omega)] <;> omega
  have e4 : cellGValue n (11) = 14 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (11 = 0) by omega), if_neg (show ¬ (11 = 1) by omega), if_neg (show ¬ (11 = 2) by omega), if_pos (show (11)+3 ≤ n by omega)] <;> omega
  have e5 : cellYValue n (1) = 4 := by
    unfold cellYValue
    simp only [ite_true,ite_false,if_pos (show 1 < n-2 by omega)] <;> omega
  have e6 : cellRhoInverseValue n (4) = 3 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (4 ≤ 1) by omega), if_neg (show ¬ (4 = 2) by omega)] <;> omega
  have e7 : cellGValue n (3) = 6 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (3 = 0) by omega), if_neg (show ¬ (3 = 1) by omega), if_neg (show ¬ (3 = 2) by omega), if_pos (show (3)+3 ≤ n by omega)] <;> omega
  have e8 : cellRhoInverseValue n (6) = 5 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (6 ≤ 1) by omega), if_neg (show ¬ (6 = 2) by omega)] <;> omega
  have e9 : cellGInverseValue n (11) = 8 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (11 = 0) by omega), if_neg (show ¬ (11 = 1) by omega), if_neg (show ¬ (11 = 2) by omega), if_neg (show ¬ (11 = 3) by omega), if_neg (show ¬ (11 = 4) by omega), if_neg (show ¬ (11 = 5) by omega)] <;> omega
  have e10 : cellRhoValue n (8) = 9 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (8 ≤ 1) by omega), if_pos (show 8 < n by omega)] <;> omega
  have e11 : cellGInverseValue n (9) = 6 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (9 = 0) by omega), if_neg (show ¬ (9 = 1) by omega), if_neg (show ¬ (9 = 2) by omega), if_neg (show ¬ (9 = 3) by omega), if_neg (show ¬ (9 = 4) by omega), if_neg (show ¬ (9 = 5) by omega)] <;> omega
  have e12 : cellGInverseValue n (6) = 3 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (6 = 0) by omega), if_neg (show ¬ (6 = 1) by omega), if_neg (show ¬ (6 = 2) by omega), if_neg (show ¬ (6 = 3) by omega), if_neg (show ¬ (6 = 4) by omega), if_neg (show ¬ (6 = 5) by omega)] <;> omega
  have e13 : cellRhoValue n (3) = 4 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (3 ≤ 1) by omega), if_pos (show 3 < n by omega)] <;> omega
  have e14 : cellGInverseValue n (4) = 2 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (4 = 0) by omega), if_neg (show ¬ (4 = 1) by omega), if_neg (show ¬ (4 = 2) by omega), if_neg (show ¬ (4 = 3) by omega), if_pos (show 4 = 4 by omega)] <;> omega
  have e15 : cellRhoValue n (2) = 3 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (2 ≤ 1) by omega), if_pos (show 2 < n by omega)] <;> omega
  have e16 : cellRhoInverseValue n (3) = 2 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (3 ≤ 1) by omega), if_neg (show ¬ (3 = 2) by omega)] <;> omega
  have e17 : cellGValue n (2) = 4 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (2 = 0) by omega), if_neg (show ¬ (2 = 1) by omega), if_pos (show 2 = 2 by omega)] <;> omega
  have e18 : cellGValue n (4) = 7 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (4 = 0) by omega), if_neg (show ¬ (4 = 1) by omega), if_neg (show ¬ (4 = 2) by omega), if_pos (show (4)+3 ≤ n by omega)] <;> omega
  have e19 : cellRhoInverseValue n (7) = 6 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (7 ≤ 1) by omega), if_neg (show ¬ (7 = 2) by omega)] <;> omega
  have e20 : cellGValue n (6) = 9 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (6 = 0) by omega), if_neg (show ¬ (6 = 1) by omega), if_neg (show ¬ (6 = 2) by omega), if_pos (show (6)+3 ≤ n by omega)] <;> omega
  have e21 : cellRhoInverseValue n (9) = 8 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (9 ≤ 1) by omega), if_neg (show ¬ (9 = 2) by omega)] <;> omega
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21] <;> omega

theorem case_2 (n i : ℕ) (hn : 18≤n) (hi : i≤n) (h : i=2) : EqCoord n i := by
  unfold EqCoord
  rewrite [h]
  have e0 : iValue n (2) = 3 := by
    unfold iValue
    simp only [ite_true,ite_false,if_neg (show ¬ (2 = 0) by omega), if_neg (show ¬ (2 = 1) by omega), if_pos (show (2)+3 < n by omega)] <;> omega
  have e1 : cellGValue n (3) = 6 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (3 = 0) by omega), if_neg (show ¬ (3 = 1) by omega), if_neg (show ¬ (3 = 2) by omega), if_pos (show (3)+3 ≤ n by omega)] <;> omega
  have e2 : cellGValue n (6) = 9 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (6 = 0) by omega), if_neg (show ¬ (6 = 1) by omega), if_neg (show ¬ (6 = 2) by omega), if_pos (show (6)+3 ≤ n by omega)] <;> omega
  have e3 : cellGValue n (9) = 12 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (9 = 0) by omega), if_neg (show ¬ (9 = 1) by omega), if_neg (show ¬ (9 = 2) by omega), if_pos (show (9)+3 ≤ n by omega)] <;> omega
  have e4 : cellGValue n (12) = 15 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (12 = 0) by omega), if_neg (show ¬ (12 = 1) by omega), if_neg (show ¬ (12 = 2) by omega), if_pos (show (12)+3 ≤ n by omega)] <;> omega
  have e5 : cellYValue n (2) = 5 := by
    unfold cellYValue
    simp only [ite_true,ite_false,if_pos (show 2 < n-2 by omega)] <;> omega
  have e6 : cellRhoInverseValue n (5) = 4 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (5 ≤ 1) by omega), if_neg (show ¬ (5 = 2) by omega)] <;> omega
  have e7 : cellGValue n (4) = 7 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (4 = 0) by omega), if_neg (show ¬ (4 = 1) by omega), if_neg (show ¬ (4 = 2) by omega), if_pos (show (4)+3 ≤ n by omega)] <;> omega
  have e8 : cellRhoInverseValue n (7) = 6 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (7 ≤ 1) by omega), if_neg (show ¬ (7 = 2) by omega)] <;> omega
  have e9 : cellGInverseValue n (12) = 9 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (12 = 0) by omega), if_neg (show ¬ (12 = 1) by omega), if_neg (show ¬ (12 = 2) by omega), if_neg (show ¬ (12 = 3) by omega), if_neg (show ¬ (12 = 4) by omega), if_neg (show ¬ (12 = 5) by omega)] <;> omega
  have e10 : cellRhoValue n (9) = 10 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (9 ≤ 1) by omega), if_pos (show 9 < n by omega)] <;> omega
  have e11 : cellGInverseValue n (10) = 7 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (10 = 0) by omega), if_neg (show ¬ (10 = 1) by omega), if_neg (show ¬ (10 = 2) by omega), if_neg (show ¬ (10 = 3) by omega), if_neg (show ¬ (10 = 4) by omega), if_neg (show ¬ (10 = 5) by omega)] <;> omega
  have e12 : cellGInverseValue n (7) = 4 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (7 = 0) by omega), if_neg (show ¬ (7 = 1) by omega), if_neg (show ¬ (7 = 2) by omega), if_neg (show ¬ (7 = 3) by omega), if_neg (show ¬ (7 = 4) by omega), if_neg (show ¬ (7 = 5) by omega)] <;> omega
  have e13 : cellRhoValue n (4) = 5 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_neg (show ¬ (4 ≤ 1) by omega), if_pos (show 4 < n by omega)] <;> omega
  have e14 : cellGInverseValue n (5) = 1 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (5 = 0) by omega), if_neg (show ¬ (5 = 1) by omega), if_neg (show ¬ (5 = 2) by omega), if_neg (show ¬ (5 = 3) by omega), if_neg (show ¬ (5 = 4) by omega), if_pos (show 5 = 5 by omega)] <;> omega
  have e15 : cellRhoValue n (1) = 1 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_pos (show 1 ≤ 1 by omega)] <;> omega
  have e16 : cellRhoInverseValue n (1) = 1 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_pos (show 1 ≤ 1 by omega)] <;> omega
  have e17 : cellGValue n (1) = 5 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (1 = 0) by omega), if_pos (show 1 = 1 by omega)] <;> omega
  have e18 : cellGValue n (5) = 8 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (5 = 0) by omega), if_neg (show ¬ (5 = 1) by omega), if_neg (show ¬ (5 = 2) by omega), if_pos (show (5)+3 ≤ n by omega)] <;> omega
  have e19 : cellRhoInverseValue n (8) = 7 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (8 ≤ 1) by omega), if_neg (show ¬ (8 = 2) by omega)] <;> omega
  have e20 : cellGValue n (7) = 10 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_neg (show ¬ (7 = 0) by omega), if_neg (show ¬ (7 = 1) by omega), if_neg (show ¬ (7 = 2) by omega), if_pos (show (7)+3 ≤ n by omega)] <;> omega
  have e21 : cellRhoInverseValue n (10) = 9 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_neg (show ¬ (10 ≤ 1) by omega), if_neg (show ¬ (10 = 2) by omega)] <;> omega
  simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21] <;> omega

theorem case_3 (n i : ℕ) (hn : 18≤n) (hi : i≤n) (h : i=n-0) : EqCoord n i := by
  unfold EqCoord
  rewrite [h]
  have e0 : iValue n (n) = 0 := by
    unfold iValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n = 0) by omega), if_neg (show ¬ (n = 1) by omega), if_neg (show ¬ ((n)+3 < n) by omega), if_neg (show ¬ ((n)+3 = n) by omega), if_neg (show ¬ ((n)+2 = n) by omega), if_neg (show ¬ ((n)+1 = n) by omega)] <;> omega
  have e1 : cellGValue n (0) = 0 := by
    unfold cellGValue
    simp only [ite_true,ite_false,if_pos (show 0 = 0 by omega)] <;> omega
  have e2 : cellYValue n (n) = 0 := by
    unfold cellYValue
    simp only [ite_true,ite_false,if_neg (show ¬ (n < n-2) by omega), if_neg (show ¬ (n = n-2) by omega), if_neg (show ¬ (n = n-1) by omega)] <;> omega
  have e3 : cellRhoInverseValue n (0) = 0 := by
    unfold cellRhoInverseValue
    simp only [ite_true,ite_false,if_pos (show 0 ≤ 1 by omega)] <;> omega
  have e4 : cellGInverseValue n (0) = 0 := by
    unfold cellGInverseValue
    simp only [ite_true,ite_false,if_pos (show 0 = 0 by omega)] <;> omega
  have e5 : cellRhoValue n (0) = 0 := by
    unfold cellRhoValue
    simp only [ite_true,ite_false,if_pos (show 0 ≤ 1 by omega)] <;> omega
  simp only [Nat.sub_zero,e0,e1,e2,e3,e4,e5] <;> omega

end UniformSlot553
