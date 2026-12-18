import ScalarDefs531
import Mathlib.Tactic.IntervalCases
import Lean.Elab.Tactic.Omega
namespace FourY531
set_option linter.deprecated false
private theorem low0 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (0) = right D (0) := by
  have l0 : r2 D (0) = 2 := by
    unfold r2; rw [if_pos (by omega : (0)+2 < D+1)] <;> omega
  have l1 : zp D (2) = D - 5 := by
    unfold zp; rw [if_neg (by omega : ¬((2) = D)), if_pos (by omega : (2)<7)] <;> omega
  have hh : (D - 5) % 3 = 1 := by omega
  have a0 : li D (D - 5) = D - 2 := by
    unfold li; rw [if_neg (by omega : ¬((D - 5) = D)), if_neg (by omega : ¬((D - 5) = D - 1)), if_neg (by omega : ¬((D - 5) = D - 2)), if_neg (by omega : ¬((D - 5) = D - 3)), if_neg (by omega : ¬((D - 5) = D - 4))] <;> omega
  have a1 : li D (D - 2) = 1 := by
    unfold li; rw [if_neg (by omega : ¬((D - 2) = D)), if_neg (by omega : ¬((D - 2) = D - 1)), if_pos (by omega : (D - 2) = D - 2)] <;> omega
  have r0 : tid D (0) = 1 := by
    unfold tid; rw [if_neg (by omega : ¬((0) = D)), if_neg (by omega : ¬((0) = D - 1)), if_neg (by omega : ¬((0) = D - 2))] <;> omega
  have r1 : e D (1) = 5 := by
    unfold e; rw [if_neg (by omega : ¬((1) = 0)), if_pos (by omega : (1) = 1)] <;> omega
  have r2s : swap (5) = 5 := by
    unfold swap; rw [if_neg (by omega : ¬((5) = 0)), if_neg (by omega : ¬((5) = 1)), if_neg (by omega : ¬((5) = 2)), if_neg (by omega : ¬((5) = 3))] <;> omega
  have r2x : x D (5) = 3 := by
    unfold x; rw [if_neg (by omega : ¬((5) = 0)), if_neg (by omega : ¬((5) = 1)), if_neg (by omega : ¬((5) = 2)), if_neg (by omega : ¬((5) = 3)), if_neg (by omega : ¬((5) = 4)), if_neg (by omega : ¬((5) = D - 1)), if_neg (by omega : ¬((5) = D)), if_neg (by omega : ¬((5)%3=0)), if_neg (by omega : ¬((5)%3=1))] <;> omega
  have r2 : y D (5) = 3 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (3) = 2 := by
    unfold swap; rw [if_neg (by omega : ¬((3) = 0)), if_neg (by omega : ¬((3) = 1)), if_neg (by omega : ¬((3) = 2)), if_pos (by omega : (3) = 3)] <;> omega
  have r3x : x D (2) = 1 := by
    unfold x; rw [if_neg (by omega : ¬((2) = 0)), if_neg (by omega : ¬((2) = 1)), if_pos (by omega : (2) = 2)] <;> omega
  have r3 : y D (3) = 1 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (1) = 0 := by
    unfold swap; rw [if_neg (by omega : ¬((1) = 0)), if_pos (by omega : (1) = 1)] <;> omega
  have r4x : x D (0) = D - 2 := by
    unfold x; rw [if_pos (by omega : (0) = 0)] <;> omega
  have r4 : y D (1) = D - 2 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (D - 2) = D - 2 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 2) = 0)), if_neg (by omega : ¬((D - 2) = 1)), if_neg (by omega : ¬((D - 2) = 2)), if_neg (by omega : ¬((D - 2) = 3))] <;> omega
  have r5x : x D (D - 2) = D - 5 := by
    unfold x; rw [if_neg (by omega : ¬((D - 2) = 0)), if_neg (by omega : ¬((D - 2) = 1)), if_neg (by omega : ¬((D - 2) = 2)), if_neg (by omega : ¬((D - 2) = 3)), if_neg (by omega : ¬((D - 2) = 4)), if_neg (by omega : ¬((D - 2) = D - 1)), if_neg (by omega : ¬((D - 2) = D)), if_neg (by omega : ¬((D - 2)%3=0)), if_pos (by omega : (D - 2)%3=1)] <;> omega
  have r5 : y D (D - 2) = D - 5 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (D - 5) = 1 := by
    unfold e; rw [if_neg (by omega : ¬((D - 5) = 0)), if_neg (by omega : ¬((D - 5) = 1)), if_neg (by omega : ¬((D - 5) = 2)), if_neg (by omega : ¬((D - 5)<D-6)), if_neg (by omega : ¬((D - 5) = D - 6)), if_pos (by omega : (D - 5) = D - 5)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_pos hh, a0, a1, r0, r1, r2, r3, r4, r5, r6]
private theorem high0 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (D) = right D (D) := by
  have l0 : r2 D (D) = 1 := by
    unfold r2; rw [if_neg (by omega : ¬((D)+2 < D+1))] <;> omega
  have l1 : zp D (1) = D - 6 := by
    unfold zp; rw [if_neg (by omega : ¬((1) = D)), if_pos (by omega : (1)<7)] <;> omega
  have hh : (D - 6) % 3 ≠ 1 := by omega
  have a0 : li D (D - 6) = D - 3 := by
    unfold li; rw [if_neg (by omega : ¬((D - 6) = D)), if_neg (by omega : ¬((D - 6) = D - 1)), if_neg (by omega : ¬((D - 6) = D - 2)), if_neg (by omega : ¬((D - 6) = D - 3)), if_neg (by omega : ¬((D - 6) = D - 4))] <;> omega
  have a1 : li D (D - 3) = D - 1 := by
    unfold li; rw [if_neg (by omega : ¬((D - 3) = D)), if_neg (by omega : ¬((D - 3) = D - 1)), if_neg (by omega : ¬((D - 3) = D - 2)), if_pos (by omega : (D - 3) = D - 3)] <;> omega
  have a2 : li D (D - 1) = 2 := by
    unfold li; rw [if_neg (by omega : ¬((D - 1) = D)), if_pos (by omega : (D - 1) = D - 1)] <;> omega
  have r0 : tid D (D) = 0 := by
    unfold tid; rw [if_pos (by omega : (D) = D)] <;> omega
  have r1 : e D (0) = 7 := by
    unfold e; rw [if_pos (by omega : (0) = 0)] <;> omega
  have r2s : swap (7) = 7 := by
    unfold swap; rw [if_neg (by omega : ¬((7) = 0)), if_neg (by omega : ¬((7) = 1)), if_neg (by omega : ¬((7) = 2)), if_neg (by omega : ¬((7) = 3))] <;> omega
  have r2x : x D (7) = 4 := by
    unfold x; rw [if_neg (by omega : ¬((7) = 0)), if_neg (by omega : ¬((7) = 1)), if_neg (by omega : ¬((7) = 2)), if_neg (by omega : ¬((7) = 3)), if_neg (by omega : ¬((7) = 4)), if_neg (by omega : ¬((7) = D - 1)), if_neg (by omega : ¬((7) = D)), if_neg (by omega : ¬((7)%3=0)), if_pos (by omega : (7)%3=1)] <;> omega
  have r2 : y D (7) = 4 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (4) = 4 := by
    unfold swap; rw [if_neg (by omega : ¬((4) = 0)), if_neg (by omega : ¬((4) = 1)), if_neg (by omega : ¬((4) = 2)), if_neg (by omega : ¬((4) = 3))] <;> omega
  have r3x : x D (4) = 0 := by
    unfold x; rw [if_neg (by omega : ¬((4) = 0)), if_neg (by omega : ¬((4) = 1)), if_neg (by omega : ¬((4) = 2)), if_neg (by omega : ¬((4) = 3)), if_pos (by omega : (4) = 4)] <;> omega
  have r3 : y D (4) = 0 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (0) = 1 := by
    unfold swap; rw [if_pos (by omega : (0) = 0)] <;> omega
  have r4x : x D (1) = D - 1 := by
    unfold x; rw [if_neg (by omega : ¬((1) = 0)), if_pos (by omega : (1) = 1)] <;> omega
  have r4 : y D (0) = D - 1 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (D - 1) = D - 1 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 1) = 0)), if_neg (by omega : ¬((D - 1) = 1)), if_neg (by omega : ¬((D - 1) = 2)), if_neg (by omega : ¬((D - 1) = 3))] <;> omega
  have r5x : x D (D - 1) = D := by
    unfold x; rw [if_neg (by omega : ¬((D - 1) = 0)), if_neg (by omega : ¬((D - 1) = 1)), if_neg (by omega : ¬((D - 1) = 2)), if_neg (by omega : ¬((D - 1) = 3)), if_neg (by omega : ¬((D - 1) = 4)), if_pos (by omega : (D - 1) = D - 1)] <;> omega
  have r5 : y D (D - 1) = D := (congrArg (x D) r5s).trans r5x
  have r6 : e D (D) = 2 := by
    unfold e; rw [if_neg (by omega : ¬((D) = 0)), if_neg (by omega : ¬((D) = 1)), if_neg (by omega : ¬((D) = 2)), if_neg (by omega : ¬((D)<D-6)), if_neg (by omega : ¬((D) = D - 6)), if_neg (by omega : ¬((D) = D - 5)), if_neg (by omega : ¬((D) = D - 4)), if_neg (by omega : ¬((D) = D - 3)), if_neg (by omega : ¬((D) = D - 2)), if_neg (by omega : ¬((D) = D - 1))] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_neg hh, a0, a1, a2, r0, r1, r2, r3, r4, r5, r6]
private theorem low1 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (1) = right D (1) := by
  have l0 : r2 D (1) = 3 := by
    unfold r2; rw [if_pos (by omega : (1)+2 < D+1)] <;> omega
  have l1 : zp D (3) = D - 4 := by
    unfold zp; rw [if_neg (by omega : ¬((3) = D)), if_pos (by omega : (3)<7)] <;> omega
  have hh : (D - 4) % 3 ≠ 1 := by omega
  have a0 : li D (D - 4) = D := by
    unfold li; rw [if_neg (by omega : ¬((D - 4) = D)), if_neg (by omega : ¬((D - 4) = D - 1)), if_neg (by omega : ¬((D - 4) = D - 2)), if_neg (by omega : ¬((D - 4) = D - 3)), if_pos (by omega : (D - 4) = D - 4)] <;> omega
  have a1 : li D (D) = 0 := by
    unfold li; rw [if_pos (by omega : (D) = D)] <;> omega
  have a2 : li D (0) = 3 := by
    unfold li; rw [if_neg (by omega : ¬((0) = D)), if_neg (by omega : ¬((0) = D - 1)), if_neg (by omega : ¬((0) = D - 2)), if_neg (by omega : ¬((0) = D - 3)), if_neg (by omega : ¬((0) = D - 4))] <;> omega
  have r0 : tid D (1) = 2 := by
    unfold tid; rw [if_neg (by omega : ¬((1) = D)), if_neg (by omega : ¬((1) = D - 1)), if_neg (by omega : ¬((1) = D - 2))] <;> omega
  have r1 : e D (2) = 6 := by
    unfold e; rw [if_neg (by omega : ¬((2) = 0)), if_neg (by omega : ¬((2) = 1)), if_pos (by omega : (2) = 2)] <;> omega
  have r2s : swap (6) = 6 := by
    unfold swap; rw [if_neg (by omega : ¬((6) = 0)), if_neg (by omega : ¬((6) = 1)), if_neg (by omega : ¬((6) = 2)), if_neg (by omega : ¬((6) = 3))] <;> omega
  have r2x : x D (6) = 5 := by
    unfold x; rw [if_neg (by omega : ¬((6) = 0)), if_neg (by omega : ¬((6) = 1)), if_neg (by omega : ¬((6) = 2)), if_neg (by omega : ¬((6) = 3)), if_neg (by omega : ¬((6) = 4)), if_neg (by omega : ¬((6) = D - 1)), if_neg (by omega : ¬((6) = D)), if_pos (by omega : (6)%3=0)] <;> omega
  have r2 : y D (6) = 5 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (5) = 5 := by
    unfold swap; rw [if_neg (by omega : ¬((5) = 0)), if_neg (by omega : ¬((5) = 1)), if_neg (by omega : ¬((5) = 2)), if_neg (by omega : ¬((5) = 3))] <;> omega
  have r3x : x D (5) = 3 := by
    unfold x; rw [if_neg (by omega : ¬((5) = 0)), if_neg (by omega : ¬((5) = 1)), if_neg (by omega : ¬((5) = 2)), if_neg (by omega : ¬((5) = 3)), if_neg (by omega : ¬((5) = 4)), if_neg (by omega : ¬((5) = D - 1)), if_neg (by omega : ¬((5) = D)), if_neg (by omega : ¬((5)%3=0)), if_neg (by omega : ¬((5)%3=1))] <;> omega
  have r3 : y D (5) = 3 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (3) = 2 := by
    unfold swap; rw [if_neg (by omega : ¬((3) = 0)), if_neg (by omega : ¬((3) = 1)), if_neg (by omega : ¬((3) = 2)), if_pos (by omega : (3) = 3)] <;> omega
  have r4x : x D (2) = 1 := by
    unfold x; rw [if_neg (by omega : ¬((2) = 0)), if_neg (by omega : ¬((2) = 1)), if_pos (by omega : (2) = 2)] <;> omega
  have r4 : y D (3) = 1 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (1) = 0 := by
    unfold swap; rw [if_neg (by omega : ¬((1) = 0)), if_pos (by omega : (1) = 1)] <;> omega
  have r5x : x D (0) = D - 2 := by
    unfold x; rw [if_pos (by omega : (0) = 0)] <;> omega
  have r5 : y D (1) = D - 2 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (D - 2) = 3 := by
    unfold e; rw [if_neg (by omega : ¬((D - 2) = 0)), if_neg (by omega : ¬((D - 2) = 1)), if_neg (by omega : ¬((D - 2) = 2)), if_neg (by omega : ¬((D - 2)<D-6)), if_neg (by omega : ¬((D - 2) = D - 6)), if_neg (by omega : ¬((D - 2) = D - 5)), if_neg (by omega : ¬((D - 2) = D - 4)), if_neg (by omega : ¬((D - 2) = D - 3)), if_pos (by omega : (D - 2) = D - 2)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_neg hh, a0, a1, a2, r0, r1, r2, r3, r4, r5, r6]
private theorem high1 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (D - 1) = right D (D - 1) := by
  have l0 : r2 D (D - 1) = 0 := by
    unfold r2; rw [if_neg (by omega : ¬((D - 1)+2 < D+1))] <;> omega
  have l1 : zp D (0) = D - 7 := by
    unfold zp; rw [if_neg (by omega : ¬((0) = D)), if_pos (by omega : (0)<7)] <;> omega
  have hh : (D - 7) % 3 ≠ 1 := by omega
  have a0 : li D (D - 7) = D - 4 := by
    unfold li; rw [if_neg (by omega : ¬((D - 7) = D)), if_neg (by omega : ¬((D - 7) = D - 1)), if_neg (by omega : ¬((D - 7) = D - 2)), if_neg (by omega : ¬((D - 7) = D - 3)), if_neg (by omega : ¬((D - 7) = D - 4))] <;> omega
  have a1 : li D (D - 4) = D := by
    unfold li; rw [if_neg (by omega : ¬((D - 4) = D)), if_neg (by omega : ¬((D - 4) = D - 1)), if_neg (by omega : ¬((D - 4) = D - 2)), if_neg (by omega : ¬((D - 4) = D - 3)), if_pos (by omega : (D - 4) = D - 4)] <;> omega
  have a2 : li D (D) = 0 := by
    unfold li; rw [if_pos (by omega : (D) = D)] <;> omega
  have r0 : tid D (D - 1) = D - 1 := by
    unfold tid; rw [if_neg (by omega : ¬((D - 1) = D)), if_pos (by omega : (D - 1) = D - 1)] <;> omega
  have r1 : e D (D - 1) = 4 := by
    unfold e; rw [if_neg (by omega : ¬((D - 1) = 0)), if_neg (by omega : ¬((D - 1) = 1)), if_neg (by omega : ¬((D - 1) = 2)), if_neg (by omega : ¬((D - 1)<D-6)), if_neg (by omega : ¬((D - 1) = D - 6)), if_neg (by omega : ¬((D - 1) = D - 5)), if_neg (by omega : ¬((D - 1) = D - 4)), if_neg (by omega : ¬((D - 1) = D - 3)), if_neg (by omega : ¬((D - 1) = D - 2)), if_pos (by omega : (D - 1) = D - 1)] <;> omega
  have r2s : swap (4) = 4 := by
    unfold swap; rw [if_neg (by omega : ¬((4) = 0)), if_neg (by omega : ¬((4) = 1)), if_neg (by omega : ¬((4) = 2)), if_neg (by omega : ¬((4) = 3))] <;> omega
  have r2x : x D (4) = 0 := by
    unfold x; rw [if_neg (by omega : ¬((4) = 0)), if_neg (by omega : ¬((4) = 1)), if_neg (by omega : ¬((4) = 2)), if_neg (by omega : ¬((4) = 3)), if_pos (by omega : (4) = 4)] <;> omega
  have r2 : y D (4) = 0 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (0) = 1 := by
    unfold swap; rw [if_pos (by omega : (0) = 0)] <;> omega
  have r3x : x D (1) = D - 1 := by
    unfold x; rw [if_neg (by omega : ¬((1) = 0)), if_pos (by omega : (1) = 1)] <;> omega
  have r3 : y D (0) = D - 1 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (D - 1) = D - 1 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 1) = 0)), if_neg (by omega : ¬((D - 1) = 1)), if_neg (by omega : ¬((D - 1) = 2)), if_neg (by omega : ¬((D - 1) = 3))] <;> omega
  have r4x : x D (D - 1) = D := by
    unfold x; rw [if_neg (by omega : ¬((D - 1) = 0)), if_neg (by omega : ¬((D - 1) = 1)), if_neg (by omega : ¬((D - 1) = 2)), if_neg (by omega : ¬((D - 1) = 3)), if_neg (by omega : ¬((D - 1) = 4)), if_pos (by omega : (D - 1) = D - 1)] <;> omega
  have r4 : y D (D - 1) = D := (congrArg (x D) r4s).trans r4x
  have r5s : swap (D) = D := by
    unfold swap; rw [if_neg (by omega : ¬((D) = 0)), if_neg (by omega : ¬((D) = 1)), if_neg (by omega : ¬((D) = 2)), if_neg (by omega : ¬((D) = 3))] <;> omega
  have r5x : x D (D) = D - 3 := by
    unfold x; rw [if_neg (by omega : ¬((D) = 0)), if_neg (by omega : ¬((D) = 1)), if_neg (by omega : ¬((D) = 2)), if_neg (by omega : ¬((D) = 3)), if_neg (by omega : ¬((D) = 4)), if_neg (by omega : ¬((D) = D - 1)), if_pos (by omega : (D) = D)] <;> omega
  have r5 : y D (D) = D - 3 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (D - 3) = 0 := by
    unfold e; rw [if_neg (by omega : ¬((D - 3) = 0)), if_neg (by omega : ¬((D - 3) = 1)), if_neg (by omega : ¬((D - 3) = 2)), if_neg (by omega : ¬((D - 3)<D-6)), if_neg (by omega : ¬((D - 3) = D - 6)), if_neg (by omega : ¬((D - 3) = D - 5)), if_neg (by omega : ¬((D - 3) = D - 4)), if_pos (by omega : (D - 3) = D - 3)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_neg hh, a0, a1, a2, r0, r1, r2, r3, r4, r5, r6]
private theorem low2 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (2) = right D (2) := by
  have l0 : r2 D (2) = 4 := by
    unfold r2; rw [if_pos (by omega : (2)+2 < D+1)] <;> omega
  have l1 : zp D (4) = D - 3 := by
    unfold zp; rw [if_neg (by omega : ¬((4) = D)), if_pos (by omega : (4)<7)] <;> omega
  have hh : (D - 3) % 3 ≠ 1 := by omega
  have a0 : li D (D - 3) = D - 1 := by
    unfold li; rw [if_neg (by omega : ¬((D - 3) = D)), if_neg (by omega : ¬((D - 3) = D - 1)), if_neg (by omega : ¬((D - 3) = D - 2)), if_pos (by omega : (D - 3) = D - 3)] <;> omega
  have a1 : li D (D - 1) = 2 := by
    unfold li; rw [if_neg (by omega : ¬((D - 1) = D)), if_pos (by omega : (D - 1) = D - 1)] <;> omega
  have a2 : li D (2) = 5 := by
    unfold li; rw [if_neg (by omega : ¬((2) = D)), if_neg (by omega : ¬((2) = D - 1)), if_neg (by omega : ¬((2) = D - 2)), if_neg (by omega : ¬((2) = D - 3)), if_neg (by omega : ¬((2) = D - 4))] <;> omega
  have r0 : tid D (2) = 3 := by
    unfold tid; rw [if_neg (by omega : ¬((2) = D)), if_neg (by omega : ¬((2) = D - 1)), if_neg (by omega : ¬((2) = D - 2))] <;> omega
  have r1 : e D (3) = 8 := by
    unfold e; rw [if_neg (by omega : ¬((3) = 0)), if_neg (by omega : ¬((3) = 1)), if_neg (by omega : ¬((3) = 2)), if_pos (by omega : (3)<D-6), if_pos (by omega : (3)%3=0)] <;> omega
  have r2s : swap (8) = 8 := by
    unfold swap; rw [if_neg (by omega : ¬((8) = 0)), if_neg (by omega : ¬((8) = 1)), if_neg (by omega : ¬((8) = 2)), if_neg (by omega : ¬((8) = 3))] <;> omega
  have r2x : x D (8) = 6 := by
    unfold x; rw [if_neg (by omega : ¬((8) = 0)), if_neg (by omega : ¬((8) = 1)), if_neg (by omega : ¬((8) = 2)), if_neg (by omega : ¬((8) = 3)), if_neg (by omega : ¬((8) = 4)), if_neg (by omega : ¬((8) = D - 1)), if_neg (by omega : ¬((8) = D)), if_neg (by omega : ¬((8)%3=0)), if_neg (by omega : ¬((8)%3=1))] <;> omega
  have r2 : y D (8) = 6 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (6) = 6 := by
    unfold swap; rw [if_neg (by omega : ¬((6) = 0)), if_neg (by omega : ¬((6) = 1)), if_neg (by omega : ¬((6) = 2)), if_neg (by omega : ¬((6) = 3))] <;> omega
  have r3x : x D (6) = 5 := by
    unfold x; rw [if_neg (by omega : ¬((6) = 0)), if_neg (by omega : ¬((6) = 1)), if_neg (by omega : ¬((6) = 2)), if_neg (by omega : ¬((6) = 3)), if_neg (by omega : ¬((6) = 4)), if_neg (by omega : ¬((6) = D - 1)), if_neg (by omega : ¬((6) = D)), if_pos (by omega : (6)%3=0)] <;> omega
  have r3 : y D (6) = 5 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (5) = 5 := by
    unfold swap; rw [if_neg (by omega : ¬((5) = 0)), if_neg (by omega : ¬((5) = 1)), if_neg (by omega : ¬((5) = 2)), if_neg (by omega : ¬((5) = 3))] <;> omega
  have r4x : x D (5) = 3 := by
    unfold x; rw [if_neg (by omega : ¬((5) = 0)), if_neg (by omega : ¬((5) = 1)), if_neg (by omega : ¬((5) = 2)), if_neg (by omega : ¬((5) = 3)), if_neg (by omega : ¬((5) = 4)), if_neg (by omega : ¬((5) = D - 1)), if_neg (by omega : ¬((5) = D)), if_neg (by omega : ¬((5)%3=0)), if_neg (by omega : ¬((5)%3=1))] <;> omega
  have r4 : y D (5) = 3 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (3) = 2 := by
    unfold swap; rw [if_neg (by omega : ¬((3) = 0)), if_neg (by omega : ¬((3) = 1)), if_neg (by omega : ¬((3) = 2)), if_pos (by omega : (3) = 3)] <;> omega
  have r5x : x D (2) = 1 := by
    unfold x; rw [if_neg (by omega : ¬((2) = 0)), if_neg (by omega : ¬((2) = 1)), if_pos (by omega : (2) = 2)] <;> omega
  have r5 : y D (3) = 1 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (1) = 5 := by
    unfold e; rw [if_neg (by omega : ¬((1) = 0)), if_pos (by omega : (1) = 1)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_neg hh, a0, a1, a2, r0, r1, r2, r3, r4, r5, r6]
private theorem high2 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (D - 2) = right D (D - 2) := by
  have l0 : r2 D (D - 2) = D := by
    unfold r2; rw [if_pos (by omega : (D - 2)+2 < D+1)] <;> omega
  have l1 : zp D (D) = D := by
    unfold zp; rw [if_pos (by omega : (D) = D)] <;> omega
  have hh : (D) % 3 ≠ 1 := by omega
  have a0 : li D (D) = 0 := by
    unfold li; rw [if_pos (by omega : (D) = D)] <;> omega
  have a1 : li D (0) = 3 := by
    unfold li; rw [if_neg (by omega : ¬((0) = D)), if_neg (by omega : ¬((0) = D - 1)), if_neg (by omega : ¬((0) = D - 2)), if_neg (by omega : ¬((0) = D - 3)), if_neg (by omega : ¬((0) = D - 4))] <;> omega
  have a2 : li D (3) = 6 := by
    unfold li; rw [if_neg (by omega : ¬((3) = D)), if_neg (by omega : ¬((3) = D - 1)), if_neg (by omega : ¬((3) = D - 2)), if_neg (by omega : ¬((3) = D - 3)), if_neg (by omega : ¬((3) = D - 4))] <;> omega
  have r0 : tid D (D - 2) = D := by
    unfold tid; rw [if_neg (by omega : ¬((D - 2) = D)), if_neg (by omega : ¬((D - 2) = D - 1)), if_pos (by omega : (D - 2) = D - 2)] <;> omega
  have r1 : e D (D) = 2 := by
    unfold e; rw [if_neg (by omega : ¬((D) = 0)), if_neg (by omega : ¬((D) = 1)), if_neg (by omega : ¬((D) = 2)), if_neg (by omega : ¬((D)<D-6)), if_neg (by omega : ¬((D) = D - 6)), if_neg (by omega : ¬((D) = D - 5)), if_neg (by omega : ¬((D) = D - 4)), if_neg (by omega : ¬((D) = D - 3)), if_neg (by omega : ¬((D) = D - 2)), if_neg (by omega : ¬((D) = D - 1))] <;> omega
  have r2s : swap (2) = 3 := by
    unfold swap; rw [if_neg (by omega : ¬((2) = 0)), if_neg (by omega : ¬((2) = 1)), if_pos (by omega : (2) = 2)] <;> omega
  have r2x : x D (3) = 2 := by
    unfold x; rw [if_neg (by omega : ¬((3) = 0)), if_neg (by omega : ¬((3) = 1)), if_neg (by omega : ¬((3) = 2)), if_pos (by omega : (3) = 3)] <;> omega
  have r2 : y D (2) = 2 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (2) = 3 := by
    unfold swap; rw [if_neg (by omega : ¬((2) = 0)), if_neg (by omega : ¬((2) = 1)), if_pos (by omega : (2) = 2)] <;> omega
  have r3x : x D (3) = 2 := by
    unfold x; rw [if_neg (by omega : ¬((3) = 0)), if_neg (by omega : ¬((3) = 1)), if_neg (by omega : ¬((3) = 2)), if_pos (by omega : (3) = 3)] <;> omega
  have r3 : y D (2) = 2 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (2) = 3 := by
    unfold swap; rw [if_neg (by omega : ¬((2) = 0)), if_neg (by omega : ¬((2) = 1)), if_pos (by omega : (2) = 2)] <;> omega
  have r4x : x D (3) = 2 := by
    unfold x; rw [if_neg (by omega : ¬((3) = 0)), if_neg (by omega : ¬((3) = 1)), if_neg (by omega : ¬((3) = 2)), if_pos (by omega : (3) = 3)] <;> omega
  have r4 : y D (2) = 2 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (2) = 3 := by
    unfold swap; rw [if_neg (by omega : ¬((2) = 0)), if_neg (by omega : ¬((2) = 1)), if_pos (by omega : (2) = 2)] <;> omega
  have r5x : x D (3) = 2 := by
    unfold x; rw [if_neg (by omega : ¬((3) = 0)), if_neg (by omega : ¬((3) = 1)), if_neg (by omega : ¬((3) = 2)), if_pos (by omega : (3) = 3)] <;> omega
  have r5 : y D (2) = 2 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (2) = 6 := by
    unfold e; rw [if_neg (by omega : ¬((2) = 0)), if_neg (by omega : ¬((2) = 1)), if_pos (by omega : (2) = 2)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_neg hh, a0, a1, a2, r0, r1, r2, r3, r4, r5, r6]
private theorem low3 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (3) = right D (3) := by
  have l0 : r2 D (3) = 5 := by
    unfold r2; rw [if_pos (by omega : (3)+2 < D+1)] <;> omega
  have l1 : zp D (5) = D - 2 := by
    unfold zp; rw [if_neg (by omega : ¬((5) = D)), if_pos (by omega : (5)<7)] <;> omega
  have hh : (D - 2) % 3 = 1 := by omega
  have a0 : li D (D - 2) = 1 := by
    unfold li; rw [if_neg (by omega : ¬((D - 2) = D)), if_neg (by omega : ¬((D - 2) = D - 1)), if_pos (by omega : (D - 2) = D - 2)] <;> omega
  have a1 : li D (1) = 4 := by
    unfold li; rw [if_neg (by omega : ¬((1) = D)), if_neg (by omega : ¬((1) = D - 1)), if_neg (by omega : ¬((1) = D - 2)), if_neg (by omega : ¬((1) = D - 3)), if_neg (by omega : ¬((1) = D - 4))] <;> omega
  have r0 : tid D (3) = 4 := by
    unfold tid; rw [if_neg (by omega : ¬((3) = D)), if_neg (by omega : ¬((3) = D - 1)), if_neg (by omega : ¬((3) = D - 2))] <;> omega
  have r1 : e D (4) = 10 := by
    unfold e; rw [if_neg (by omega : ¬((4) = 0)), if_neg (by omega : ¬((4) = 1)), if_neg (by omega : ¬((4) = 2)), if_pos (by omega : (4)<D-6), if_neg (by omega : ¬((4)%3=0)), if_pos (by omega : (4)%3=1)] <;> omega
  have r2s : swap (10) = 10 := by
    unfold swap; rw [if_neg (by omega : ¬((10) = 0)), if_neg (by omega : ¬((10) = 1)), if_neg (by omega : ¬((10) = 2)), if_neg (by omega : ¬((10) = 3))] <;> omega
  have r2x : x D (10) = 7 := by
    unfold x; rw [if_neg (by omega : ¬((10) = 0)), if_neg (by omega : ¬((10) = 1)), if_neg (by omega : ¬((10) = 2)), if_neg (by omega : ¬((10) = 3)), if_neg (by omega : ¬((10) = 4)), if_neg (by omega : ¬((10) = D - 1)), if_neg (by omega : ¬((10) = D)), if_neg (by omega : ¬((10)%3=0)), if_pos (by omega : (10)%3=1)] <;> omega
  have r2 : y D (10) = 7 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (7) = 7 := by
    unfold swap; rw [if_neg (by omega : ¬((7) = 0)), if_neg (by omega : ¬((7) = 1)), if_neg (by omega : ¬((7) = 2)), if_neg (by omega : ¬((7) = 3))] <;> omega
  have r3x : x D (7) = 4 := by
    unfold x; rw [if_neg (by omega : ¬((7) = 0)), if_neg (by omega : ¬((7) = 1)), if_neg (by omega : ¬((7) = 2)), if_neg (by omega : ¬((7) = 3)), if_neg (by omega : ¬((7) = 4)), if_neg (by omega : ¬((7) = D - 1)), if_neg (by omega : ¬((7) = D)), if_neg (by omega : ¬((7)%3=0)), if_pos (by omega : (7)%3=1)] <;> omega
  have r3 : y D (7) = 4 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (4) = 4 := by
    unfold swap; rw [if_neg (by omega : ¬((4) = 0)), if_neg (by omega : ¬((4) = 1)), if_neg (by omega : ¬((4) = 2)), if_neg (by omega : ¬((4) = 3))] <;> omega
  have r4x : x D (4) = 0 := by
    unfold x; rw [if_neg (by omega : ¬((4) = 0)), if_neg (by omega : ¬((4) = 1)), if_neg (by omega : ¬((4) = 2)), if_neg (by omega : ¬((4) = 3)), if_pos (by omega : (4) = 4)] <;> omega
  have r4 : y D (4) = 0 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (0) = 1 := by
    unfold swap; rw [if_pos (by omega : (0) = 0)] <;> omega
  have r5x : x D (1) = D - 1 := by
    unfold x; rw [if_neg (by omega : ¬((1) = 0)), if_pos (by omega : (1) = 1)] <;> omega
  have r5 : y D (0) = D - 1 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (D - 1) = 4 := by
    unfold e; rw [if_neg (by omega : ¬((D - 1) = 0)), if_neg (by omega : ¬((D - 1) = 1)), if_neg (by omega : ¬((D - 1) = 2)), if_neg (by omega : ¬((D - 1)<D-6)), if_neg (by omega : ¬((D - 1) = D - 6)), if_neg (by omega : ¬((D - 1) = D - 5)), if_neg (by omega : ¬((D - 1) = D - 4)), if_neg (by omega : ¬((D - 1) = D - 3)), if_neg (by omega : ¬((D - 1) = D - 2)), if_pos (by omega : (D - 1) = D - 1)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_pos hh, a0, a1, r0, r1, r2, r3, r4, r5, r6]
private theorem high3 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (D - 3) = right D (D - 3) := by
  have l0 : r2 D (D - 3) = D - 1 := by
    unfold r2; rw [if_pos (by omega : (D - 3)+2 < D+1)] <;> omega
  have l1 : zp D (D - 1) = D - 8 := by
    unfold zp; rw [if_neg (by omega : ¬((D - 1) = D)), if_neg (by omega : ¬((D - 1)<7))] <;> omega
  have hh : (D - 8) % 3 = 1 := by omega
  have a0 : li D (D - 8) = D - 5 := by
    unfold li; rw [if_neg (by omega : ¬((D - 8) = D)), if_neg (by omega : ¬((D - 8) = D - 1)), if_neg (by omega : ¬((D - 8) = D - 2)), if_neg (by omega : ¬((D - 8) = D - 3)), if_neg (by omega : ¬((D - 8) = D - 4))] <;> omega
  have a1 : li D (D - 5) = D - 2 := by
    unfold li; rw [if_neg (by omega : ¬((D - 5) = D)), if_neg (by omega : ¬((D - 5) = D - 1)), if_neg (by omega : ¬((D - 5) = D - 2)), if_neg (by omega : ¬((D - 5) = D - 3)), if_neg (by omega : ¬((D - 5) = D - 4))] <;> omega
  have r0 : tid D (D - 3) = D - 2 := by
    unfold tid; rw [if_neg (by omega : ¬((D - 3) = D)), if_neg (by omega : ¬((D - 3) = D - 1)), if_neg (by omega : ¬((D - 3) = D - 2))] <;> omega
  have r1 : e D (D - 2) = 3 := by
    unfold e; rw [if_neg (by omega : ¬((D - 2) = 0)), if_neg (by omega : ¬((D - 2) = 1)), if_neg (by omega : ¬((D - 2) = 2)), if_neg (by omega : ¬((D - 2)<D-6)), if_neg (by omega : ¬((D - 2) = D - 6)), if_neg (by omega : ¬((D - 2) = D - 5)), if_neg (by omega : ¬((D - 2) = D - 4)), if_neg (by omega : ¬((D - 2) = D - 3)), if_pos (by omega : (D - 2) = D - 2)] <;> omega
  have r2s : swap (3) = 2 := by
    unfold swap; rw [if_neg (by omega : ¬((3) = 0)), if_neg (by omega : ¬((3) = 1)), if_neg (by omega : ¬((3) = 2)), if_pos (by omega : (3) = 3)] <;> omega
  have r2x : x D (2) = 1 := by
    unfold x; rw [if_neg (by omega : ¬((2) = 0)), if_neg (by omega : ¬((2) = 1)), if_pos (by omega : (2) = 2)] <;> omega
  have r2 : y D (3) = 1 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (1) = 0 := by
    unfold swap; rw [if_neg (by omega : ¬((1) = 0)), if_pos (by omega : (1) = 1)] <;> omega
  have r3x : x D (0) = D - 2 := by
    unfold x; rw [if_pos (by omega : (0) = 0)] <;> omega
  have r3 : y D (1) = D - 2 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (D - 2) = D - 2 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 2) = 0)), if_neg (by omega : ¬((D - 2) = 1)), if_neg (by omega : ¬((D - 2) = 2)), if_neg (by omega : ¬((D - 2) = 3))] <;> omega
  have r4x : x D (D - 2) = D - 5 := by
    unfold x; rw [if_neg (by omega : ¬((D - 2) = 0)), if_neg (by omega : ¬((D - 2) = 1)), if_neg (by omega : ¬((D - 2) = 2)), if_neg (by omega : ¬((D - 2) = 3)), if_neg (by omega : ¬((D - 2) = 4)), if_neg (by omega : ¬((D - 2) = D - 1)), if_neg (by omega : ¬((D - 2) = D)), if_neg (by omega : ¬((D - 2)%3=0)), if_pos (by omega : (D - 2)%3=1)] <;> omega
  have r4 : y D (D - 2) = D - 5 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (D - 5) = D - 5 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 5) = 0)), if_neg (by omega : ¬((D - 5) = 1)), if_neg (by omega : ¬((D - 5) = 2)), if_neg (by omega : ¬((D - 5) = 3))] <;> omega
  have r5x : x D (D - 5) = D - 8 := by
    unfold x; rw [if_neg (by omega : ¬((D - 5) = 0)), if_neg (by omega : ¬((D - 5) = 1)), if_neg (by omega : ¬((D - 5) = 2)), if_neg (by omega : ¬((D - 5) = 3)), if_neg (by omega : ¬((D - 5) = 4)), if_neg (by omega : ¬((D - 5) = D - 1)), if_neg (by omega : ¬((D - 5) = D)), if_neg (by omega : ¬((D - 5)%3=0)), if_pos (by omega : (D - 5)%3=1)] <;> omega
  have r5 : y D (D - 5) = D - 8 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (D - 8) = D - 2 := by
    unfold e; rw [if_neg (by omega : ¬((D - 8) = 0)), if_neg (by omega : ¬((D - 8) = 1)), if_neg (by omega : ¬((D - 8) = 2)), if_pos (by omega : (D - 8)<D-6), if_neg (by omega : ¬((D - 8)%3=0)), if_pos (by omega : (D - 8)%3=1)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_pos hh, a0, a1, r0, r1, r2, r3, r4, r5, r6]
private theorem low4 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (4) = right D (4) := by
  have l0 : r2 D (4) = 6 := by
    unfold r2; rw [if_pos (by omega : (4)+2 < D+1)] <;> omega
  have l1 : zp D (6) = D - 1 := by
    unfold zp; rw [if_neg (by omega : ¬((6) = D)), if_pos (by omega : (6)<7)] <;> omega
  have hh : (D - 1) % 3 ≠ 1 := by omega
  have a0 : li D (D - 1) = 2 := by
    unfold li; rw [if_neg (by omega : ¬((D - 1) = D)), if_pos (by omega : (D - 1) = D - 1)] <;> omega
  have a1 : li D (2) = 5 := by
    unfold li; rw [if_neg (by omega : ¬((2) = D)), if_neg (by omega : ¬((2) = D - 1)), if_neg (by omega : ¬((2) = D - 2)), if_neg (by omega : ¬((2) = D - 3)), if_neg (by omega : ¬((2) = D - 4))] <;> omega
  have a2 : li D (5) = 8 := by
    unfold li; rw [if_neg (by omega : ¬((5) = D)), if_neg (by omega : ¬((5) = D - 1)), if_neg (by omega : ¬((5) = D - 2)), if_neg (by omega : ¬((5) = D - 3)), if_neg (by omega : ¬((5) = D - 4))] <;> omega
  have r0 : tid D (4) = 5 := by
    unfold tid; rw [if_neg (by omega : ¬((4) = D)), if_neg (by omega : ¬((4) = D - 1)), if_neg (by omega : ¬((4) = D - 2))] <;> omega
  have r1 : e D (5) = 9 := by
    unfold e; rw [if_neg (by omega : ¬((5) = 0)), if_neg (by omega : ¬((5) = 1)), if_neg (by omega : ¬((5) = 2)), if_pos (by omega : (5)<D-6), if_neg (by omega : ¬((5)%3=0)), if_neg (by omega : ¬((5)%3=1))] <;> omega
  have r2s : swap (9) = 9 := by
    unfold swap; rw [if_neg (by omega : ¬((9) = 0)), if_neg (by omega : ¬((9) = 1)), if_neg (by omega : ¬((9) = 2)), if_neg (by omega : ¬((9) = 3))] <;> omega
  have r2x : x D (9) = 8 := by
    unfold x; rw [if_neg (by omega : ¬((9) = 0)), if_neg (by omega : ¬((9) = 1)), if_neg (by omega : ¬((9) = 2)), if_neg (by omega : ¬((9) = 3)), if_neg (by omega : ¬((9) = 4)), if_neg (by omega : ¬((9) = D - 1)), if_neg (by omega : ¬((9) = D)), if_pos (by omega : (9)%3=0)] <;> omega
  have r2 : y D (9) = 8 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (8) = 8 := by
    unfold swap; rw [if_neg (by omega : ¬((8) = 0)), if_neg (by omega : ¬((8) = 1)), if_neg (by omega : ¬((8) = 2)), if_neg (by omega : ¬((8) = 3))] <;> omega
  have r3x : x D (8) = 6 := by
    unfold x; rw [if_neg (by omega : ¬((8) = 0)), if_neg (by omega : ¬((8) = 1)), if_neg (by omega : ¬((8) = 2)), if_neg (by omega : ¬((8) = 3)), if_neg (by omega : ¬((8) = 4)), if_neg (by omega : ¬((8) = D - 1)), if_neg (by omega : ¬((8) = D)), if_neg (by omega : ¬((8)%3=0)), if_neg (by omega : ¬((8)%3=1))] <;> omega
  have r3 : y D (8) = 6 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (6) = 6 := by
    unfold swap; rw [if_neg (by omega : ¬((6) = 0)), if_neg (by omega : ¬((6) = 1)), if_neg (by omega : ¬((6) = 2)), if_neg (by omega : ¬((6) = 3))] <;> omega
  have r4x : x D (6) = 5 := by
    unfold x; rw [if_neg (by omega : ¬((6) = 0)), if_neg (by omega : ¬((6) = 1)), if_neg (by omega : ¬((6) = 2)), if_neg (by omega : ¬((6) = 3)), if_neg (by omega : ¬((6) = 4)), if_neg (by omega : ¬((6) = D - 1)), if_neg (by omega : ¬((6) = D)), if_pos (by omega : (6)%3=0)] <;> omega
  have r4 : y D (6) = 5 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (5) = 5 := by
    unfold swap; rw [if_neg (by omega : ¬((5) = 0)), if_neg (by omega : ¬((5) = 1)), if_neg (by omega : ¬((5) = 2)), if_neg (by omega : ¬((5) = 3))] <;> omega
  have r5x : x D (5) = 3 := by
    unfold x; rw [if_neg (by omega : ¬((5) = 0)), if_neg (by omega : ¬((5) = 1)), if_neg (by omega : ¬((5) = 2)), if_neg (by omega : ¬((5) = 3)), if_neg (by omega : ¬((5) = 4)), if_neg (by omega : ¬((5) = D - 1)), if_neg (by omega : ¬((5) = D)), if_neg (by omega : ¬((5)%3=0)), if_neg (by omega : ¬((5)%3=1))] <;> omega
  have r5 : y D (5) = 3 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (3) = 8 := by
    unfold e; rw [if_neg (by omega : ¬((3) = 0)), if_neg (by omega : ¬((3) = 1)), if_neg (by omega : ¬((3) = 2)), if_pos (by omega : (3)<D-6), if_pos (by omega : (3)%3=0)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_neg hh, a0, a1, a2, r0, r1, r2, r3, r4, r5, r6]
private theorem high4 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (D - 4) = right D (D - 4) := by
  have l0 : r2 D (D - 4) = D - 2 := by
    unfold r2; rw [if_pos (by omega : (D - 4)+2 < D+1)] <;> omega
  have l1 : zp D (D - 2) = D - 9 := by
    unfold zp; rw [if_neg (by omega : ¬((D - 2) = D)), if_neg (by omega : ¬((D - 2)<7))] <;> omega
  have hh : (D - 9) % 3 ≠ 1 := by omega
  have a0 : li D (D - 9) = D - 6 := by
    unfold li; rw [if_neg (by omega : ¬((D - 9) = D)), if_neg (by omega : ¬((D - 9) = D - 1)), if_neg (by omega : ¬((D - 9) = D - 2)), if_neg (by omega : ¬((D - 9) = D - 3)), if_neg (by omega : ¬((D - 9) = D - 4))] <;> omega
  have a1 : li D (D - 6) = D - 3 := by
    unfold li; rw [if_neg (by omega : ¬((D - 6) = D)), if_neg (by omega : ¬((D - 6) = D - 1)), if_neg (by omega : ¬((D - 6) = D - 2)), if_neg (by omega : ¬((D - 6) = D - 3)), if_neg (by omega : ¬((D - 6) = D - 4))] <;> omega
  have a2 : li D (D - 3) = D - 1 := by
    unfold li; rw [if_neg (by omega : ¬((D - 3) = D)), if_neg (by omega : ¬((D - 3) = D - 1)), if_neg (by omega : ¬((D - 3) = D - 2)), if_pos (by omega : (D - 3) = D - 3)] <;> omega
  have r0 : tid D (D - 4) = D - 3 := by
    unfold tid; rw [if_neg (by omega : ¬((D - 4) = D)), if_neg (by omega : ¬((D - 4) = D - 1)), if_neg (by omega : ¬((D - 4) = D - 2))] <;> omega
  have r1 : e D (D - 3) = 0 := by
    unfold e; rw [if_neg (by omega : ¬((D - 3) = 0)), if_neg (by omega : ¬((D - 3) = 1)), if_neg (by omega : ¬((D - 3) = 2)), if_neg (by omega : ¬((D - 3)<D-6)), if_neg (by omega : ¬((D - 3) = D - 6)), if_neg (by omega : ¬((D - 3) = D - 5)), if_neg (by omega : ¬((D - 3) = D - 4)), if_pos (by omega : (D - 3) = D - 3)] <;> omega
  have r2s : swap (0) = 1 := by
    unfold swap; rw [if_pos (by omega : (0) = 0)] <;> omega
  have r2x : x D (1) = D - 1 := by
    unfold x; rw [if_neg (by omega : ¬((1) = 0)), if_pos (by omega : (1) = 1)] <;> omega
  have r2 : y D (0) = D - 1 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (D - 1) = D - 1 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 1) = 0)), if_neg (by omega : ¬((D - 1) = 1)), if_neg (by omega : ¬((D - 1) = 2)), if_neg (by omega : ¬((D - 1) = 3))] <;> omega
  have r3x : x D (D - 1) = D := by
    unfold x; rw [if_neg (by omega : ¬((D - 1) = 0)), if_neg (by omega : ¬((D - 1) = 1)), if_neg (by omega : ¬((D - 1) = 2)), if_neg (by omega : ¬((D - 1) = 3)), if_neg (by omega : ¬((D - 1) = 4)), if_pos (by omega : (D - 1) = D - 1)] <;> omega
  have r3 : y D (D - 1) = D := (congrArg (x D) r3s).trans r3x
  have r4s : swap (D) = D := by
    unfold swap; rw [if_neg (by omega : ¬((D) = 0)), if_neg (by omega : ¬((D) = 1)), if_neg (by omega : ¬((D) = 2)), if_neg (by omega : ¬((D) = 3))] <;> omega
  have r4x : x D (D) = D - 3 := by
    unfold x; rw [if_neg (by omega : ¬((D) = 0)), if_neg (by omega : ¬((D) = 1)), if_neg (by omega : ¬((D) = 2)), if_neg (by omega : ¬((D) = 3)), if_neg (by omega : ¬((D) = 4)), if_neg (by omega : ¬((D) = D - 1)), if_pos (by omega : (D) = D)] <;> omega
  have r4 : y D (D) = D - 3 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (D - 3) = D - 3 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 3) = 0)), if_neg (by omega : ¬((D - 3) = 1)), if_neg (by omega : ¬((D - 3) = 2)), if_neg (by omega : ¬((D - 3) = 3))] <;> omega
  have r5x : x D (D - 3) = D - 4 := by
    unfold x; rw [if_neg (by omega : ¬((D - 3) = 0)), if_neg (by omega : ¬((D - 3) = 1)), if_neg (by omega : ¬((D - 3) = 2)), if_neg (by omega : ¬((D - 3) = 3)), if_neg (by omega : ¬((D - 3) = 4)), if_neg (by omega : ¬((D - 3) = D - 1)), if_neg (by omega : ¬((D - 3) = D)), if_pos (by omega : (D - 3)%3=0)] <;> omega
  have r5 : y D (D - 3) = D - 4 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (D - 4) = D - 1 := by
    unfold e; rw [if_neg (by omega : ¬((D - 4) = 0)), if_neg (by omega : ¬((D - 4) = 1)), if_neg (by omega : ¬((D - 4) = 2)), if_neg (by omega : ¬((D - 4)<D-6)), if_neg (by omega : ¬((D - 4) = D - 6)), if_neg (by omega : ¬((D - 4) = D - 5)), if_pos (by omega : (D - 4) = D - 4)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_neg hh, a0, a1, a2, r0, r1, r2, r3, r4, r5, r6]
private theorem low5 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (5) = right D (5) := by
  have l0 : r2 D (5) = 7 := by
    unfold r2; rw [if_pos (by omega : (5)+2 < D+1)] <;> omega
  have l1 : zp D (7) = 0 := by
    unfold zp; rw [if_neg (by omega : ¬((7) = D)), if_neg (by omega : ¬((7)<7))] <;> omega
  have hh : (0) % 3 ≠ 1 := by omega
  have a0 : li D (0) = 3 := by
    unfold li; rw [if_neg (by omega : ¬((0) = D)), if_neg (by omega : ¬((0) = D - 1)), if_neg (by omega : ¬((0) = D - 2)), if_neg (by omega : ¬((0) = D - 3)), if_neg (by omega : ¬((0) = D - 4))] <;> omega
  have a1 : li D (3) = 6 := by
    unfold li; rw [if_neg (by omega : ¬((3) = D)), if_neg (by omega : ¬((3) = D - 1)), if_neg (by omega : ¬((3) = D - 2)), if_neg (by omega : ¬((3) = D - 3)), if_neg (by omega : ¬((3) = D - 4))] <;> omega
  have a2 : li D (6) = 9 := by
    unfold li; rw [if_neg (by omega : ¬((6) = D)), if_neg (by omega : ¬((6) = D - 1)), if_neg (by omega : ¬((6) = D - 2)), if_neg (by omega : ¬((6) = D - 3)), if_neg (by omega : ¬((6) = D - 4))] <;> omega
  have r0 : tid D (5) = 6 := by
    unfold tid; rw [if_neg (by omega : ¬((5) = D)), if_neg (by omega : ¬((5) = D - 1)), if_neg (by omega : ¬((5) = D - 2))] <;> omega
  have r1 : e D (6) = 11 := by
    unfold e; rw [if_neg (by omega : ¬((6) = 0)), if_neg (by omega : ¬((6) = 1)), if_neg (by omega : ¬((6) = 2)), if_pos (by omega : (6)<D-6), if_pos (by omega : (6)%3=0)] <;> omega
  have r2s : swap (11) = 11 := by
    unfold swap; rw [if_neg (by omega : ¬((11) = 0)), if_neg (by omega : ¬((11) = 1)), if_neg (by omega : ¬((11) = 2)), if_neg (by omega : ¬((11) = 3))] <;> omega
  have r2x : x D (11) = 9 := by
    unfold x; rw [if_neg (by omega : ¬((11) = 0)), if_neg (by omega : ¬((11) = 1)), if_neg (by omega : ¬((11) = 2)), if_neg (by omega : ¬((11) = 3)), if_neg (by omega : ¬((11) = 4)), if_neg (by omega : ¬((11) = D - 1)), if_neg (by omega : ¬((11) = D)), if_neg (by omega : ¬((11)%3=0)), if_neg (by omega : ¬((11)%3=1))] <;> omega
  have r2 : y D (11) = 9 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (9) = 9 := by
    unfold swap; rw [if_neg (by omega : ¬((9) = 0)), if_neg (by omega : ¬((9) = 1)), if_neg (by omega : ¬((9) = 2)), if_neg (by omega : ¬((9) = 3))] <;> omega
  have r3x : x D (9) = 8 := by
    unfold x; rw [if_neg (by omega : ¬((9) = 0)), if_neg (by omega : ¬((9) = 1)), if_neg (by omega : ¬((9) = 2)), if_neg (by omega : ¬((9) = 3)), if_neg (by omega : ¬((9) = 4)), if_neg (by omega : ¬((9) = D - 1)), if_neg (by omega : ¬((9) = D)), if_pos (by omega : (9)%3=0)] <;> omega
  have r3 : y D (9) = 8 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (8) = 8 := by
    unfold swap; rw [if_neg (by omega : ¬((8) = 0)), if_neg (by omega : ¬((8) = 1)), if_neg (by omega : ¬((8) = 2)), if_neg (by omega : ¬((8) = 3))] <;> omega
  have r4x : x D (8) = 6 := by
    unfold x; rw [if_neg (by omega : ¬((8) = 0)), if_neg (by omega : ¬((8) = 1)), if_neg (by omega : ¬((8) = 2)), if_neg (by omega : ¬((8) = 3)), if_neg (by omega : ¬((8) = 4)), if_neg (by omega : ¬((8) = D - 1)), if_neg (by omega : ¬((8) = D)), if_neg (by omega : ¬((8)%3=0)), if_neg (by omega : ¬((8)%3=1))] <;> omega
  have r4 : y D (8) = 6 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (6) = 6 := by
    unfold swap; rw [if_neg (by omega : ¬((6) = 0)), if_neg (by omega : ¬((6) = 1)), if_neg (by omega : ¬((6) = 2)), if_neg (by omega : ¬((6) = 3))] <;> omega
  have r5x : x D (6) = 5 := by
    unfold x; rw [if_neg (by omega : ¬((6) = 0)), if_neg (by omega : ¬((6) = 1)), if_neg (by omega : ¬((6) = 2)), if_neg (by omega : ¬((6) = 3)), if_neg (by omega : ¬((6) = 4)), if_neg (by omega : ¬((6) = D - 1)), if_neg (by omega : ¬((6) = D)), if_pos (by omega : (6)%3=0)] <;> omega
  have r5 : y D (6) = 5 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (5) = 9 := by
    unfold e; rw [if_neg (by omega : ¬((5) = 0)), if_neg (by omega : ¬((5) = 1)), if_neg (by omega : ¬((5) = 2)), if_pos (by omega : (5)<D-6), if_neg (by omega : ¬((5)%3=0)), if_neg (by omega : ¬((5)%3=1))] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_neg hh, a0, a1, a2, r0, r1, r2, r3, r4, r5, r6]
private theorem high5 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (D - 5) = right D (D - 5) := by
  have l0 : r2 D (D - 5) = D - 3 := by
    unfold r2; rw [if_pos (by omega : (D - 5)+2 < D+1)] <;> omega
  have l1 : zp D (D - 3) = D - 10 := by
    unfold zp; rw [if_neg (by omega : ¬((D - 3) = D)), if_neg (by omega : ¬((D - 3)<7))] <;> omega
  have hh : (D - 10) % 3 ≠ 1 := by omega
  have a0 : li D (D - 10) = D - 7 := by
    unfold li; rw [if_neg (by omega : ¬((D - 10) = D)), if_neg (by omega : ¬((D - 10) = D - 1)), if_neg (by omega : ¬((D - 10) = D - 2)), if_neg (by omega : ¬((D - 10) = D - 3)), if_neg (by omega : ¬((D - 10) = D - 4))] <;> omega
  have a1 : li D (D - 7) = D - 4 := by
    unfold li; rw [if_neg (by omega : ¬((D - 7) = D)), if_neg (by omega : ¬((D - 7) = D - 1)), if_neg (by omega : ¬((D - 7) = D - 2)), if_neg (by omega : ¬((D - 7) = D - 3)), if_neg (by omega : ¬((D - 7) = D - 4))] <;> omega
  have a2 : li D (D - 4) = D := by
    unfold li; rw [if_neg (by omega : ¬((D - 4) = D)), if_neg (by omega : ¬((D - 4) = D - 1)), if_neg (by omega : ¬((D - 4) = D - 2)), if_neg (by omega : ¬((D - 4) = D - 3)), if_pos (by omega : (D - 4) = D - 4)] <;> omega
  have r0 : tid D (D - 5) = D - 4 := by
    unfold tid; rw [if_neg (by omega : ¬((D - 5) = D)), if_neg (by omega : ¬((D - 5) = D - 1)), if_neg (by omega : ¬((D - 5) = D - 2))] <;> omega
  have r1 : e D (D - 4) = D - 1 := by
    unfold e; rw [if_neg (by omega : ¬((D - 4) = 0)), if_neg (by omega : ¬((D - 4) = 1)), if_neg (by omega : ¬((D - 4) = 2)), if_neg (by omega : ¬((D - 4)<D-6)), if_neg (by omega : ¬((D - 4) = D - 6)), if_neg (by omega : ¬((D - 4) = D - 5)), if_pos (by omega : (D - 4) = D - 4)] <;> omega
  have r2s : swap (D - 1) = D - 1 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 1) = 0)), if_neg (by omega : ¬((D - 1) = 1)), if_neg (by omega : ¬((D - 1) = 2)), if_neg (by omega : ¬((D - 1) = 3))] <;> omega
  have r2x : x D (D - 1) = D := by
    unfold x; rw [if_neg (by omega : ¬((D - 1) = 0)), if_neg (by omega : ¬((D - 1) = 1)), if_neg (by omega : ¬((D - 1) = 2)), if_neg (by omega : ¬((D - 1) = 3)), if_neg (by omega : ¬((D - 1) = 4)), if_pos (by omega : (D - 1) = D - 1)] <;> omega
  have r2 : y D (D - 1) = D := (congrArg (x D) r2s).trans r2x
  have r3s : swap (D) = D := by
    unfold swap; rw [if_neg (by omega : ¬((D) = 0)), if_neg (by omega : ¬((D) = 1)), if_neg (by omega : ¬((D) = 2)), if_neg (by omega : ¬((D) = 3))] <;> omega
  have r3x : x D (D) = D - 3 := by
    unfold x; rw [if_neg (by omega : ¬((D) = 0)), if_neg (by omega : ¬((D) = 1)), if_neg (by omega : ¬((D) = 2)), if_neg (by omega : ¬((D) = 3)), if_neg (by omega : ¬((D) = 4)), if_neg (by omega : ¬((D) = D - 1)), if_pos (by omega : (D) = D)] <;> omega
  have r3 : y D (D) = D - 3 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (D - 3) = D - 3 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 3) = 0)), if_neg (by omega : ¬((D - 3) = 1)), if_neg (by omega : ¬((D - 3) = 2)), if_neg (by omega : ¬((D - 3) = 3))] <;> omega
  have r4x : x D (D - 3) = D - 4 := by
    unfold x; rw [if_neg (by omega : ¬((D - 3) = 0)), if_neg (by omega : ¬((D - 3) = 1)), if_neg (by omega : ¬((D - 3) = 2)), if_neg (by omega : ¬((D - 3) = 3)), if_neg (by omega : ¬((D - 3) = 4)), if_neg (by omega : ¬((D - 3) = D - 1)), if_neg (by omega : ¬((D - 3) = D)), if_pos (by omega : (D - 3)%3=0)] <;> omega
  have r4 : y D (D - 3) = D - 4 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (D - 4) = D - 4 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 4) = 0)), if_neg (by omega : ¬((D - 4) = 1)), if_neg (by omega : ¬((D - 4) = 2)), if_neg (by omega : ¬((D - 4) = 3))] <;> omega
  have r5x : x D (D - 4) = D - 6 := by
    unfold x; rw [if_neg (by omega : ¬((D - 4) = 0)), if_neg (by omega : ¬((D - 4) = 1)), if_neg (by omega : ¬((D - 4) = 2)), if_neg (by omega : ¬((D - 4) = 3)), if_neg (by omega : ¬((D - 4) = 4)), if_neg (by omega : ¬((D - 4) = D - 1)), if_neg (by omega : ¬((D - 4) = D)), if_neg (by omega : ¬((D - 4)%3=0)), if_neg (by omega : ¬((D - 4)%3=1))] <;> omega
  have r5 : y D (D - 4) = D - 6 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (D - 6) = D := by
    unfold e; rw [if_neg (by omega : ¬((D - 6) = 0)), if_neg (by omega : ¬((D - 6) = 1)), if_neg (by omega : ¬((D - 6) = 2)), if_neg (by omega : ¬((D - 6)<D-6)), if_pos (by omega : (D - 6) = D - 6)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_neg hh, a0, a1, a2, r0, r1, r2, r3, r4, r5, r6]
private theorem low6 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (6) = right D (6) := by
  have l0 : r2 D (6) = 8 := by
    unfold r2; rw [if_pos (by omega : (6)+2 < D+1)] <;> omega
  have l1 : zp D (8) = 1 := by
    unfold zp; rw [if_neg (by omega : ¬((8) = D)), if_neg (by omega : ¬((8)<7))] <;> omega
  have hh : (1) % 3 = 1 := by omega
  have a0 : li D (1) = 4 := by
    unfold li; rw [if_neg (by omega : ¬((1) = D)), if_neg (by omega : ¬((1) = D - 1)), if_neg (by omega : ¬((1) = D - 2)), if_neg (by omega : ¬((1) = D - 3)), if_neg (by omega : ¬((1) = D - 4))] <;> omega
  have a1 : li D (4) = 7 := by
    unfold li; rw [if_neg (by omega : ¬((4) = D)), if_neg (by omega : ¬((4) = D - 1)), if_neg (by omega : ¬((4) = D - 2)), if_neg (by omega : ¬((4) = D - 3)), if_neg (by omega : ¬((4) = D - 4))] <;> omega
  have r0 : tid D (6) = 7 := by
    unfold tid; rw [if_neg (by omega : ¬((6) = D)), if_neg (by omega : ¬((6) = D - 1)), if_neg (by omega : ¬((6) = D - 2))] <;> omega
  have r1 : e D (7) = 13 := by
    unfold e; rw [if_neg (by omega : ¬((7) = 0)), if_neg (by omega : ¬((7) = 1)), if_neg (by omega : ¬((7) = 2)), if_pos (by omega : (7)<D-6), if_neg (by omega : ¬((7)%3=0)), if_pos (by omega : (7)%3=1)] <;> omega
  have r2s : swap (13) = 13 := by
    unfold swap; rw [if_neg (by omega : ¬((13) = 0)), if_neg (by omega : ¬((13) = 1)), if_neg (by omega : ¬((13) = 2)), if_neg (by omega : ¬((13) = 3))] <;> omega
  have r2x : x D (13) = 10 := by
    unfold x; rw [if_neg (by omega : ¬((13) = 0)), if_neg (by omega : ¬((13) = 1)), if_neg (by omega : ¬((13) = 2)), if_neg (by omega : ¬((13) = 3)), if_neg (by omega : ¬((13) = 4)), if_neg (by omega : ¬((13) = D - 1)), if_neg (by omega : ¬((13) = D)), if_neg (by omega : ¬((13)%3=0)), if_pos (by omega : (13)%3=1)] <;> omega
  have r2 : y D (13) = 10 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (10) = 10 := by
    unfold swap; rw [if_neg (by omega : ¬((10) = 0)), if_neg (by omega : ¬((10) = 1)), if_neg (by omega : ¬((10) = 2)), if_neg (by omega : ¬((10) = 3))] <;> omega
  have r3x : x D (10) = 7 := by
    unfold x; rw [if_neg (by omega : ¬((10) = 0)), if_neg (by omega : ¬((10) = 1)), if_neg (by omega : ¬((10) = 2)), if_neg (by omega : ¬((10) = 3)), if_neg (by omega : ¬((10) = 4)), if_neg (by omega : ¬((10) = D - 1)), if_neg (by omega : ¬((10) = D)), if_neg (by omega : ¬((10)%3=0)), if_pos (by omega : (10)%3=1)] <;> omega
  have r3 : y D (10) = 7 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (7) = 7 := by
    unfold swap; rw [if_neg (by omega : ¬((7) = 0)), if_neg (by omega : ¬((7) = 1)), if_neg (by omega : ¬((7) = 2)), if_neg (by omega : ¬((7) = 3))] <;> omega
  have r4x : x D (7) = 4 := by
    unfold x; rw [if_neg (by omega : ¬((7) = 0)), if_neg (by omega : ¬((7) = 1)), if_neg (by omega : ¬((7) = 2)), if_neg (by omega : ¬((7) = 3)), if_neg (by omega : ¬((7) = 4)), if_neg (by omega : ¬((7) = D - 1)), if_neg (by omega : ¬((7) = D)), if_neg (by omega : ¬((7)%3=0)), if_pos (by omega : (7)%3=1)] <;> omega
  have r4 : y D (7) = 4 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (4) = 4 := by
    unfold swap; rw [if_neg (by omega : ¬((4) = 0)), if_neg (by omega : ¬((4) = 1)), if_neg (by omega : ¬((4) = 2)), if_neg (by omega : ¬((4) = 3))] <;> omega
  have r5x : x D (4) = 0 := by
    unfold x; rw [if_neg (by omega : ¬((4) = 0)), if_neg (by omega : ¬((4) = 1)), if_neg (by omega : ¬((4) = 2)), if_neg (by omega : ¬((4) = 3)), if_pos (by omega : (4) = 4)] <;> omega
  have r5 : y D (4) = 0 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (0) = 7 := by
    unfold e; rw [if_pos (by omega : (0) = 0)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_pos hh, a0, a1, r0, r1, r2, r3, r4, r5, r6]
private theorem high6 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (D - 6) = right D (D - 6) := by
  have l0 : r2 D (D - 6) = D - 4 := by
    unfold r2; rw [if_pos (by omega : (D - 6)+2 < D+1)] <;> omega
  have l1 : zp D (D - 4) = D - 11 := by
    unfold zp; rw [if_neg (by omega : ¬((D - 4) = D)), if_neg (by omega : ¬((D - 4)<7))] <;> omega
  have hh : (D - 11) % 3 = 1 := by omega
  have a0 : li D (D - 11) = D - 8 := by
    unfold li; rw [if_neg (by omega : ¬((D - 11) = D)), if_neg (by omega : ¬((D - 11) = D - 1)), if_neg (by omega : ¬((D - 11) = D - 2)), if_neg (by omega : ¬((D - 11) = D - 3)), if_neg (by omega : ¬((D - 11) = D - 4))] <;> omega
  have a1 : li D (D - 8) = D - 5 := by
    unfold li; rw [if_neg (by omega : ¬((D - 8) = D)), if_neg (by omega : ¬((D - 8) = D - 1)), if_neg (by omega : ¬((D - 8) = D - 2)), if_neg (by omega : ¬((D - 8) = D - 3)), if_neg (by omega : ¬((D - 8) = D - 4))] <;> omega
  have r0 : tid D (D - 6) = D - 5 := by
    unfold tid; rw [if_neg (by omega : ¬((D - 6) = D)), if_neg (by omega : ¬((D - 6) = D - 1)), if_neg (by omega : ¬((D - 6) = D - 2))] <;> omega
  have r1 : e D (D - 5) = 1 := by
    unfold e; rw [if_neg (by omega : ¬((D - 5) = 0)), if_neg (by omega : ¬((D - 5) = 1)), if_neg (by omega : ¬((D - 5) = 2)), if_neg (by omega : ¬((D - 5)<D-6)), if_neg (by omega : ¬((D - 5) = D - 6)), if_pos (by omega : (D - 5) = D - 5)] <;> omega
  have r2s : swap (1) = 0 := by
    unfold swap; rw [if_neg (by omega : ¬((1) = 0)), if_pos (by omega : (1) = 1)] <;> omega
  have r2x : x D (0) = D - 2 := by
    unfold x; rw [if_pos (by omega : (0) = 0)] <;> omega
  have r2 : y D (1) = D - 2 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (D - 2) = D - 2 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 2) = 0)), if_neg (by omega : ¬((D - 2) = 1)), if_neg (by omega : ¬((D - 2) = 2)), if_neg (by omega : ¬((D - 2) = 3))] <;> omega
  have r3x : x D (D - 2) = D - 5 := by
    unfold x; rw [if_neg (by omega : ¬((D - 2) = 0)), if_neg (by omega : ¬((D - 2) = 1)), if_neg (by omega : ¬((D - 2) = 2)), if_neg (by omega : ¬((D - 2) = 3)), if_neg (by omega : ¬((D - 2) = 4)), if_neg (by omega : ¬((D - 2) = D - 1)), if_neg (by omega : ¬((D - 2) = D)), if_neg (by omega : ¬((D - 2)%3=0)), if_pos (by omega : (D - 2)%3=1)] <;> omega
  have r3 : y D (D - 2) = D - 5 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (D - 5) = D - 5 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 5) = 0)), if_neg (by omega : ¬((D - 5) = 1)), if_neg (by omega : ¬((D - 5) = 2)), if_neg (by omega : ¬((D - 5) = 3))] <;> omega
  have r4x : x D (D - 5) = D - 8 := by
    unfold x; rw [if_neg (by omega : ¬((D - 5) = 0)), if_neg (by omega : ¬((D - 5) = 1)), if_neg (by omega : ¬((D - 5) = 2)), if_neg (by omega : ¬((D - 5) = 3)), if_neg (by omega : ¬((D - 5) = 4)), if_neg (by omega : ¬((D - 5) = D - 1)), if_neg (by omega : ¬((D - 5) = D)), if_neg (by omega : ¬((D - 5)%3=0)), if_pos (by omega : (D - 5)%3=1)] <;> omega
  have r4 : y D (D - 5) = D - 8 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (D - 8) = D - 8 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 8) = 0)), if_neg (by omega : ¬((D - 8) = 1)), if_neg (by omega : ¬((D - 8) = 2)), if_neg (by omega : ¬((D - 8) = 3))] <;> omega
  have r5x : x D (D - 8) = D - 11 := by
    unfold x; rw [if_neg (by omega : ¬((D - 8) = 0)), if_neg (by omega : ¬((D - 8) = 1)), if_neg (by omega : ¬((D - 8) = 2)), if_neg (by omega : ¬((D - 8) = 3)), if_neg (by omega : ¬((D - 8) = 4)), if_neg (by omega : ¬((D - 8) = D - 1)), if_neg (by omega : ¬((D - 8) = D)), if_neg (by omega : ¬((D - 8)%3=0)), if_pos (by omega : (D - 8)%3=1)] <;> omega
  have r5 : y D (D - 8) = D - 11 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (D - 11) = D - 5 := by
    unfold e; rw [if_neg (by omega : ¬((D - 11) = 0)), if_neg (by omega : ¬((D - 11) = 1)), if_neg (by omega : ¬((D - 11) = 2)), if_pos (by omega : (D - 11)<D-6), if_neg (by omega : ¬((D - 11)%3=0)), if_pos (by omega : (D - 11)%3=1)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_pos hh, a0, a1, r0, r1, r2, r3, r4, r5, r6]
private theorem low7 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (7) = right D (7) := by
  have l0 : r2 D (7) = 9 := by
    unfold r2; rw [if_pos (by omega : (7)+2 < D+1)] <;> omega
  have l1 : zp D (9) = 2 := by
    unfold zp; rw [if_neg (by omega : ¬((9) = D)), if_neg (by omega : ¬((9)<7))] <;> omega
  have hh : (2) % 3 ≠ 1 := by omega
  have a0 : li D (2) = 5 := by
    unfold li; rw [if_neg (by omega : ¬((2) = D)), if_neg (by omega : ¬((2) = D - 1)), if_neg (by omega : ¬((2) = D - 2)), if_neg (by omega : ¬((2) = D - 3)), if_neg (by omega : ¬((2) = D - 4))] <;> omega
  have a1 : li D (5) = 8 := by
    unfold li; rw [if_neg (by omega : ¬((5) = D)), if_neg (by omega : ¬((5) = D - 1)), if_neg (by omega : ¬((5) = D - 2)), if_neg (by omega : ¬((5) = D - 3)), if_neg (by omega : ¬((5) = D - 4))] <;> omega
  have a2 : li D (8) = 11 := by
    unfold li; rw [if_neg (by omega : ¬((8) = D)), if_neg (by omega : ¬((8) = D - 1)), if_neg (by omega : ¬((8) = D - 2)), if_neg (by omega : ¬((8) = D - 3)), if_neg (by omega : ¬((8) = D - 4))] <;> omega
  have r0 : tid D (7) = 8 := by
    unfold tid; rw [if_neg (by omega : ¬((7) = D)), if_neg (by omega : ¬((7) = D - 1)), if_neg (by omega : ¬((7) = D - 2))] <;> omega
  have r1 : e D (8) = 12 := by
    unfold e; rw [if_neg (by omega : ¬((8) = 0)), if_neg (by omega : ¬((8) = 1)), if_neg (by omega : ¬((8) = 2)), if_pos (by omega : (8)<D-6), if_neg (by omega : ¬((8)%3=0)), if_neg (by omega : ¬((8)%3=1))] <;> omega
  have r2s : swap (12) = 12 := by
    unfold swap; rw [if_neg (by omega : ¬((12) = 0)), if_neg (by omega : ¬((12) = 1)), if_neg (by omega : ¬((12) = 2)), if_neg (by omega : ¬((12) = 3))] <;> omega
  have r2x : x D (12) = 11 := by
    unfold x; rw [if_neg (by omega : ¬((12) = 0)), if_neg (by omega : ¬((12) = 1)), if_neg (by omega : ¬((12) = 2)), if_neg (by omega : ¬((12) = 3)), if_neg (by omega : ¬((12) = 4)), if_neg (by omega : ¬((12) = D - 1)), if_neg (by omega : ¬((12) = D)), if_pos (by omega : (12)%3=0)] <;> omega
  have r2 : y D (12) = 11 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (11) = 11 := by
    unfold swap; rw [if_neg (by omega : ¬((11) = 0)), if_neg (by omega : ¬((11) = 1)), if_neg (by omega : ¬((11) = 2)), if_neg (by omega : ¬((11) = 3))] <;> omega
  have r3x : x D (11) = 9 := by
    unfold x; rw [if_neg (by omega : ¬((11) = 0)), if_neg (by omega : ¬((11) = 1)), if_neg (by omega : ¬((11) = 2)), if_neg (by omega : ¬((11) = 3)), if_neg (by omega : ¬((11) = 4)), if_neg (by omega : ¬((11) = D - 1)), if_neg (by omega : ¬((11) = D)), if_neg (by omega : ¬((11)%3=0)), if_neg (by omega : ¬((11)%3=1))] <;> omega
  have r3 : y D (11) = 9 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (9) = 9 := by
    unfold swap; rw [if_neg (by omega : ¬((9) = 0)), if_neg (by omega : ¬((9) = 1)), if_neg (by omega : ¬((9) = 2)), if_neg (by omega : ¬((9) = 3))] <;> omega
  have r4x : x D (9) = 8 := by
    unfold x; rw [if_neg (by omega : ¬((9) = 0)), if_neg (by omega : ¬((9) = 1)), if_neg (by omega : ¬((9) = 2)), if_neg (by omega : ¬((9) = 3)), if_neg (by omega : ¬((9) = 4)), if_neg (by omega : ¬((9) = D - 1)), if_neg (by omega : ¬((9) = D)), if_pos (by omega : (9)%3=0)] <;> omega
  have r4 : y D (9) = 8 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (8) = 8 := by
    unfold swap; rw [if_neg (by omega : ¬((8) = 0)), if_neg (by omega : ¬((8) = 1)), if_neg (by omega : ¬((8) = 2)), if_neg (by omega : ¬((8) = 3))] <;> omega
  have r5x : x D (8) = 6 := by
    unfold x; rw [if_neg (by omega : ¬((8) = 0)), if_neg (by omega : ¬((8) = 1)), if_neg (by omega : ¬((8) = 2)), if_neg (by omega : ¬((8) = 3)), if_neg (by omega : ¬((8) = 4)), if_neg (by omega : ¬((8) = D - 1)), if_neg (by omega : ¬((8) = D)), if_neg (by omega : ¬((8)%3=0)), if_neg (by omega : ¬((8)%3=1))] <;> omega
  have r5 : y D (8) = 6 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (6) = 11 := by
    unfold e; rw [if_neg (by omega : ¬((6) = 0)), if_neg (by omega : ¬((6) = 1)), if_neg (by omega : ¬((6) = 2)), if_pos (by omega : (6)<D-6), if_pos (by omega : (6)%3=0)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_neg hh, a0, a1, a2, r0, r1, r2, r3, r4, r5, r6]
private theorem high7 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (D - 7) = right D (D - 7) := by
  have l0 : r2 D (D - 7) = D - 5 := by
    unfold r2; rw [if_pos (by omega : (D - 7)+2 < D+1)] <;> omega
  have l1 : zp D (D - 5) = D - 12 := by
    unfold zp; rw [if_neg (by omega : ¬((D - 5) = D)), if_neg (by omega : ¬((D - 5)<7))] <;> omega
  have hh : (D - 12) % 3 ≠ 1 := by omega
  have a0 : li D (D - 12) = D - 9 := by
    unfold li; rw [if_neg (by omega : ¬((D - 12) = D)), if_neg (by omega : ¬((D - 12) = D - 1)), if_neg (by omega : ¬((D - 12) = D - 2)), if_neg (by omega : ¬((D - 12) = D - 3)), if_neg (by omega : ¬((D - 12) = D - 4))] <;> omega
  have a1 : li D (D - 9) = D - 6 := by
    unfold li; rw [if_neg (by omega : ¬((D - 9) = D)), if_neg (by omega : ¬((D - 9) = D - 1)), if_neg (by omega : ¬((D - 9) = D - 2)), if_neg (by omega : ¬((D - 9) = D - 3)), if_neg (by omega : ¬((D - 9) = D - 4))] <;> omega
  have a2 : li D (D - 6) = D - 3 := by
    unfold li; rw [if_neg (by omega : ¬((D - 6) = D)), if_neg (by omega : ¬((D - 6) = D - 1)), if_neg (by omega : ¬((D - 6) = D - 2)), if_neg (by omega : ¬((D - 6) = D - 3)), if_neg (by omega : ¬((D - 6) = D - 4))] <;> omega
  have r0 : tid D (D - 7) = D - 6 := by
    unfold tid; rw [if_neg (by omega : ¬((D - 7) = D)), if_neg (by omega : ¬((D - 7) = D - 1)), if_neg (by omega : ¬((D - 7) = D - 2))] <;> omega
  have r1 : e D (D - 6) = D := by
    unfold e; rw [if_neg (by omega : ¬((D - 6) = 0)), if_neg (by omega : ¬((D - 6) = 1)), if_neg (by omega : ¬((D - 6) = 2)), if_neg (by omega : ¬((D - 6)<D-6)), if_pos (by omega : (D - 6) = D - 6)] <;> omega
  have r2s : swap (D) = D := by
    unfold swap; rw [if_neg (by omega : ¬((D) = 0)), if_neg (by omega : ¬((D) = 1)), if_neg (by omega : ¬((D) = 2)), if_neg (by omega : ¬((D) = 3))] <;> omega
  have r2x : x D (D) = D - 3 := by
    unfold x; rw [if_neg (by omega : ¬((D) = 0)), if_neg (by omega : ¬((D) = 1)), if_neg (by omega : ¬((D) = 2)), if_neg (by omega : ¬((D) = 3)), if_neg (by omega : ¬((D) = 4)), if_neg (by omega : ¬((D) = D - 1)), if_pos (by omega : (D) = D)] <;> omega
  have r2 : y D (D) = D - 3 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (D - 3) = D - 3 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 3) = 0)), if_neg (by omega : ¬((D - 3) = 1)), if_neg (by omega : ¬((D - 3) = 2)), if_neg (by omega : ¬((D - 3) = 3))] <;> omega
  have r3x : x D (D - 3) = D - 4 := by
    unfold x; rw [if_neg (by omega : ¬((D - 3) = 0)), if_neg (by omega : ¬((D - 3) = 1)), if_neg (by omega : ¬((D - 3) = 2)), if_neg (by omega : ¬((D - 3) = 3)), if_neg (by omega : ¬((D - 3) = 4)), if_neg (by omega : ¬((D - 3) = D - 1)), if_neg (by omega : ¬((D - 3) = D)), if_pos (by omega : (D - 3)%3=0)] <;> omega
  have r3 : y D (D - 3) = D - 4 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (D - 4) = D - 4 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 4) = 0)), if_neg (by omega : ¬((D - 4) = 1)), if_neg (by omega : ¬((D - 4) = 2)), if_neg (by omega : ¬((D - 4) = 3))] <;> omega
  have r4x : x D (D - 4) = D - 6 := by
    unfold x; rw [if_neg (by omega : ¬((D - 4) = 0)), if_neg (by omega : ¬((D - 4) = 1)), if_neg (by omega : ¬((D - 4) = 2)), if_neg (by omega : ¬((D - 4) = 3)), if_neg (by omega : ¬((D - 4) = 4)), if_neg (by omega : ¬((D - 4) = D - 1)), if_neg (by omega : ¬((D - 4) = D)), if_neg (by omega : ¬((D - 4)%3=0)), if_neg (by omega : ¬((D - 4)%3=1))] <;> omega
  have r4 : y D (D - 4) = D - 6 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (D - 6) = D - 6 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 6) = 0)), if_neg (by omega : ¬((D - 6) = 1)), if_neg (by omega : ¬((D - 6) = 2)), if_neg (by omega : ¬((D - 6) = 3))] <;> omega
  have r5x : x D (D - 6) = D - 7 := by
    unfold x; rw [if_neg (by omega : ¬((D - 6) = 0)), if_neg (by omega : ¬((D - 6) = 1)), if_neg (by omega : ¬((D - 6) = 2)), if_neg (by omega : ¬((D - 6) = 3)), if_neg (by omega : ¬((D - 6) = 4)), if_neg (by omega : ¬((D - 6) = D - 1)), if_neg (by omega : ¬((D - 6) = D)), if_pos (by omega : (D - 6)%3=0)] <;> omega
  have r5 : y D (D - 6) = D - 7 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (D - 7) = D - 3 := by
    unfold e; rw [if_neg (by omega : ¬((D - 7) = 0)), if_neg (by omega : ¬((D - 7) = 1)), if_neg (by omega : ¬((D - 7) = 2)), if_pos (by omega : (D - 7)<D-6), if_neg (by omega : ¬((D - 7)%3=0)), if_neg (by omega : ¬((D - 7)%3=1))] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_neg hh, a0, a1, a2, r0, r1, r2, r3, r4, r5, r6]
private theorem low8 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (8) = right D (8) := by
  have l0 : r2 D (8) = 10 := by
    unfold r2; rw [if_pos (by omega : (8)+2 < D+1)] <;> omega
  have l1 : zp D (10) = 3 := by
    unfold zp; rw [if_neg (by omega : ¬((10) = D)), if_neg (by omega : ¬((10)<7))] <;> omega
  have hh : (3) % 3 ≠ 1 := by omega
  have a0 : li D (3) = 6 := by
    unfold li; rw [if_neg (by omega : ¬((3) = D)), if_neg (by omega : ¬((3) = D - 1)), if_neg (by omega : ¬((3) = D - 2)), if_neg (by omega : ¬((3) = D - 3)), if_neg (by omega : ¬((3) = D - 4))] <;> omega
  have a1 : li D (6) = 9 := by
    unfold li; rw [if_neg (by omega : ¬((6) = D)), if_neg (by omega : ¬((6) = D - 1)), if_neg (by omega : ¬((6) = D - 2)), if_neg (by omega : ¬((6) = D - 3)), if_neg (by omega : ¬((6) = D - 4))] <;> omega
  have a2 : li D (9) = 12 := by
    unfold li; rw [if_neg (by omega : ¬((9) = D)), if_neg (by omega : ¬((9) = D - 1)), if_neg (by omega : ¬((9) = D - 2)), if_neg (by omega : ¬((9) = D - 3)), if_neg (by omega : ¬((9) = D - 4))] <;> omega
  have r0 : tid D (8) = 9 := by
    unfold tid; rw [if_neg (by omega : ¬((8) = D)), if_neg (by omega : ¬((8) = D - 1)), if_neg (by omega : ¬((8) = D - 2))] <;> omega
  have r1 : e D (9) = 14 := by
    unfold e; rw [if_neg (by omega : ¬((9) = 0)), if_neg (by omega : ¬((9) = 1)), if_neg (by omega : ¬((9) = 2)), if_pos (by omega : (9)<D-6), if_pos (by omega : (9)%3=0)] <;> omega
  have r2s : swap (14) = 14 := by
    unfold swap; rw [if_neg (by omega : ¬((14) = 0)), if_neg (by omega : ¬((14) = 1)), if_neg (by omega : ¬((14) = 2)), if_neg (by omega : ¬((14) = 3))] <;> omega
  have r2x : x D (14) = 12 := by
    unfold x; rw [if_neg (by omega : ¬((14) = 0)), if_neg (by omega : ¬((14) = 1)), if_neg (by omega : ¬((14) = 2)), if_neg (by omega : ¬((14) = 3)), if_neg (by omega : ¬((14) = 4)), if_neg (by omega : ¬((14) = D - 1)), if_neg (by omega : ¬((14) = D)), if_neg (by omega : ¬((14)%3=0)), if_neg (by omega : ¬((14)%3=1))] <;> omega
  have r2 : y D (14) = 12 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (12) = 12 := by
    unfold swap; rw [if_neg (by omega : ¬((12) = 0)), if_neg (by omega : ¬((12) = 1)), if_neg (by omega : ¬((12) = 2)), if_neg (by omega : ¬((12) = 3))] <;> omega
  have r3x : x D (12) = 11 := by
    unfold x; rw [if_neg (by omega : ¬((12) = 0)), if_neg (by omega : ¬((12) = 1)), if_neg (by omega : ¬((12) = 2)), if_neg (by omega : ¬((12) = 3)), if_neg (by omega : ¬((12) = 4)), if_neg (by omega : ¬((12) = D - 1)), if_neg (by omega : ¬((12) = D)), if_pos (by omega : (12)%3=0)] <;> omega
  have r3 : y D (12) = 11 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (11) = 11 := by
    unfold swap; rw [if_neg (by omega : ¬((11) = 0)), if_neg (by omega : ¬((11) = 1)), if_neg (by omega : ¬((11) = 2)), if_neg (by omega : ¬((11) = 3))] <;> omega
  have r4x : x D (11) = 9 := by
    unfold x; rw [if_neg (by omega : ¬((11) = 0)), if_neg (by omega : ¬((11) = 1)), if_neg (by omega : ¬((11) = 2)), if_neg (by omega : ¬((11) = 3)), if_neg (by omega : ¬((11) = 4)), if_neg (by omega : ¬((11) = D - 1)), if_neg (by omega : ¬((11) = D)), if_neg (by omega : ¬((11)%3=0)), if_neg (by omega : ¬((11)%3=1))] <;> omega
  have r4 : y D (11) = 9 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (9) = 9 := by
    unfold swap; rw [if_neg (by omega : ¬((9) = 0)), if_neg (by omega : ¬((9) = 1)), if_neg (by omega : ¬((9) = 2)), if_neg (by omega : ¬((9) = 3))] <;> omega
  have r5x : x D (9) = 8 := by
    unfold x; rw [if_neg (by omega : ¬((9) = 0)), if_neg (by omega : ¬((9) = 1)), if_neg (by omega : ¬((9) = 2)), if_neg (by omega : ¬((9) = 3)), if_neg (by omega : ¬((9) = 4)), if_neg (by omega : ¬((9) = D - 1)), if_neg (by omega : ¬((9) = D)), if_pos (by omega : (9)%3=0)] <;> omega
  have r5 : y D (9) = 8 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (8) = 12 := by
    unfold e; rw [if_neg (by omega : ¬((8) = 0)), if_neg (by omega : ¬((8) = 1)), if_neg (by omega : ¬((8) = 2)), if_pos (by omega : (8)<D-6), if_neg (by omega : ¬((8)%3=0)), if_neg (by omega : ¬((8)%3=1))] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_neg hh, a0, a1, a2, r0, r1, r2, r3, r4, r5, r6]
private theorem high8 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (D - 8) = right D (D - 8) := by
  have l0 : r2 D (D - 8) = D - 6 := by
    unfold r2; rw [if_pos (by omega : (D - 8)+2 < D+1)] <;> omega
  have l1 : zp D (D - 6) = D - 13 := by
    unfold zp; rw [if_neg (by omega : ¬((D - 6) = D)), if_neg (by omega : ¬((D - 6)<7))] <;> omega
  have hh : (D - 13) % 3 ≠ 1 := by omega
  have a0 : li D (D - 13) = D - 10 := by
    unfold li; rw [if_neg (by omega : ¬((D - 13) = D)), if_neg (by omega : ¬((D - 13) = D - 1)), if_neg (by omega : ¬((D - 13) = D - 2)), if_neg (by omega : ¬((D - 13) = D - 3)), if_neg (by omega : ¬((D - 13) = D - 4))] <;> omega
  have a1 : li D (D - 10) = D - 7 := by
    unfold li; rw [if_neg (by omega : ¬((D - 10) = D)), if_neg (by omega : ¬((D - 10) = D - 1)), if_neg (by omega : ¬((D - 10) = D - 2)), if_neg (by omega : ¬((D - 10) = D - 3)), if_neg (by omega : ¬((D - 10) = D - 4))] <;> omega
  have a2 : li D (D - 7) = D - 4 := by
    unfold li; rw [if_neg (by omega : ¬((D - 7) = D)), if_neg (by omega : ¬((D - 7) = D - 1)), if_neg (by omega : ¬((D - 7) = D - 2)), if_neg (by omega : ¬((D - 7) = D - 3)), if_neg (by omega : ¬((D - 7) = D - 4))] <;> omega
  have r0 : tid D (D - 8) = D - 7 := by
    unfold tid; rw [if_neg (by omega : ¬((D - 8) = D)), if_neg (by omega : ¬((D - 8) = D - 1)), if_neg (by omega : ¬((D - 8) = D - 2))] <;> omega
  have r1 : e D (D - 7) = D - 3 := by
    unfold e; rw [if_neg (by omega : ¬((D - 7) = 0)), if_neg (by omega : ¬((D - 7) = 1)), if_neg (by omega : ¬((D - 7) = 2)), if_pos (by omega : (D - 7)<D-6), if_neg (by omega : ¬((D - 7)%3=0)), if_neg (by omega : ¬((D - 7)%3=1))] <;> omega
  have r2s : swap (D - 3) = D - 3 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 3) = 0)), if_neg (by omega : ¬((D - 3) = 1)), if_neg (by omega : ¬((D - 3) = 2)), if_neg (by omega : ¬((D - 3) = 3))] <;> omega
  have r2x : x D (D - 3) = D - 4 := by
    unfold x; rw [if_neg (by omega : ¬((D - 3) = 0)), if_neg (by omega : ¬((D - 3) = 1)), if_neg (by omega : ¬((D - 3) = 2)), if_neg (by omega : ¬((D - 3) = 3)), if_neg (by omega : ¬((D - 3) = 4)), if_neg (by omega : ¬((D - 3) = D - 1)), if_neg (by omega : ¬((D - 3) = D)), if_pos (by omega : (D - 3)%3=0)] <;> omega
  have r2 : y D (D - 3) = D - 4 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (D - 4) = D - 4 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 4) = 0)), if_neg (by omega : ¬((D - 4) = 1)), if_neg (by omega : ¬((D - 4) = 2)), if_neg (by omega : ¬((D - 4) = 3))] <;> omega
  have r3x : x D (D - 4) = D - 6 := by
    unfold x; rw [if_neg (by omega : ¬((D - 4) = 0)), if_neg (by omega : ¬((D - 4) = 1)), if_neg (by omega : ¬((D - 4) = 2)), if_neg (by omega : ¬((D - 4) = 3)), if_neg (by omega : ¬((D - 4) = 4)), if_neg (by omega : ¬((D - 4) = D - 1)), if_neg (by omega : ¬((D - 4) = D)), if_neg (by omega : ¬((D - 4)%3=0)), if_neg (by omega : ¬((D - 4)%3=1))] <;> omega
  have r3 : y D (D - 4) = D - 6 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (D - 6) = D - 6 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 6) = 0)), if_neg (by omega : ¬((D - 6) = 1)), if_neg (by omega : ¬((D - 6) = 2)), if_neg (by omega : ¬((D - 6) = 3))] <;> omega
  have r4x : x D (D - 6) = D - 7 := by
    unfold x; rw [if_neg (by omega : ¬((D - 6) = 0)), if_neg (by omega : ¬((D - 6) = 1)), if_neg (by omega : ¬((D - 6) = 2)), if_neg (by omega : ¬((D - 6) = 3)), if_neg (by omega : ¬((D - 6) = 4)), if_neg (by omega : ¬((D - 6) = D - 1)), if_neg (by omega : ¬((D - 6) = D)), if_pos (by omega : (D - 6)%3=0)] <;> omega
  have r4 : y D (D - 6) = D - 7 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (D - 7) = D - 7 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 7) = 0)), if_neg (by omega : ¬((D - 7) = 1)), if_neg (by omega : ¬((D - 7) = 2)), if_neg (by omega : ¬((D - 7) = 3))] <;> omega
  have r5x : x D (D - 7) = D - 9 := by
    unfold x; rw [if_neg (by omega : ¬((D - 7) = 0)), if_neg (by omega : ¬((D - 7) = 1)), if_neg (by omega : ¬((D - 7) = 2)), if_neg (by omega : ¬((D - 7) = 3)), if_neg (by omega : ¬((D - 7) = 4)), if_neg (by omega : ¬((D - 7) = D - 1)), if_neg (by omega : ¬((D - 7) = D)), if_neg (by omega : ¬((D - 7)%3=0)), if_neg (by omega : ¬((D - 7)%3=1))] <;> omega
  have r5 : y D (D - 7) = D - 9 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (D - 9) = D - 4 := by
    unfold e; rw [if_neg (by omega : ¬((D - 9) = 0)), if_neg (by omega : ¬((D - 9) = 1)), if_neg (by omega : ¬((D - 9) = 2)), if_pos (by omega : (D - 9)<D-6), if_pos (by omega : (D - 9)%3=0)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_neg hh, a0, a1, a2, r0, r1, r2, r3, r4, r5, r6]
private theorem low9 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (9) = right D (9) := by
  have l0 : r2 D (9) = 11 := by
    unfold r2; rw [if_pos (by omega : (9)+2 < D+1)] <;> omega
  have l1 : zp D (11) = 4 := by
    unfold zp; rw [if_neg (by omega : ¬((11) = D)), if_neg (by omega : ¬((11)<7))] <;> omega
  have hh : (4) % 3 = 1 := by omega
  have a0 : li D (4) = 7 := by
    unfold li; rw [if_neg (by omega : ¬((4) = D)), if_neg (by omega : ¬((4) = D - 1)), if_neg (by omega : ¬((4) = D - 2)), if_neg (by omega : ¬((4) = D - 3)), if_neg (by omega : ¬((4) = D - 4))] <;> omega
  have a1 : li D (7) = 10 := by
    unfold li; rw [if_neg (by omega : ¬((7) = D)), if_neg (by omega : ¬((7) = D - 1)), if_neg (by omega : ¬((7) = D - 2)), if_neg (by omega : ¬((7) = D - 3)), if_neg (by omega : ¬((7) = D - 4))] <;> omega
  have r0 : tid D (9) = 10 := by
    unfold tid; rw [if_neg (by omega : ¬((9) = D)), if_neg (by omega : ¬((9) = D - 1)), if_neg (by omega : ¬((9) = D - 2))] <;> omega
  have r1 : e D (10) = 16 := by
    unfold e; rw [if_neg (by omega : ¬((10) = 0)), if_neg (by omega : ¬((10) = 1)), if_neg (by omega : ¬((10) = 2)), if_pos (by omega : (10)<D-6), if_neg (by omega : ¬((10)%3=0)), if_pos (by omega : (10)%3=1)] <;> omega
  have r2s : swap (16) = 16 := by
    unfold swap; rw [if_neg (by omega : ¬((16) = 0)), if_neg (by omega : ¬((16) = 1)), if_neg (by omega : ¬((16) = 2)), if_neg (by omega : ¬((16) = 3))] <;> omega
  have r2x : x D (16) = 13 := by
    unfold x; rw [if_neg (by omega : ¬((16) = 0)), if_neg (by omega : ¬((16) = 1)), if_neg (by omega : ¬((16) = 2)), if_neg (by omega : ¬((16) = 3)), if_neg (by omega : ¬((16) = 4)), if_neg (by omega : ¬((16) = D - 1)), if_neg (by omega : ¬((16) = D)), if_neg (by omega : ¬((16)%3=0)), if_pos (by omega : (16)%3=1)] <;> omega
  have r2 : y D (16) = 13 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (13) = 13 := by
    unfold swap; rw [if_neg (by omega : ¬((13) = 0)), if_neg (by omega : ¬((13) = 1)), if_neg (by omega : ¬((13) = 2)), if_neg (by omega : ¬((13) = 3))] <;> omega
  have r3x : x D (13) = 10 := by
    unfold x; rw [if_neg (by omega : ¬((13) = 0)), if_neg (by omega : ¬((13) = 1)), if_neg (by omega : ¬((13) = 2)), if_neg (by omega : ¬((13) = 3)), if_neg (by omega : ¬((13) = 4)), if_neg (by omega : ¬((13) = D - 1)), if_neg (by omega : ¬((13) = D)), if_neg (by omega : ¬((13)%3=0)), if_pos (by omega : (13)%3=1)] <;> omega
  have r3 : y D (13) = 10 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (10) = 10 := by
    unfold swap; rw [if_neg (by omega : ¬((10) = 0)), if_neg (by omega : ¬((10) = 1)), if_neg (by omega : ¬((10) = 2)), if_neg (by omega : ¬((10) = 3))] <;> omega
  have r4x : x D (10) = 7 := by
    unfold x; rw [if_neg (by omega : ¬((10) = 0)), if_neg (by omega : ¬((10) = 1)), if_neg (by omega : ¬((10) = 2)), if_neg (by omega : ¬((10) = 3)), if_neg (by omega : ¬((10) = 4)), if_neg (by omega : ¬((10) = D - 1)), if_neg (by omega : ¬((10) = D)), if_neg (by omega : ¬((10)%3=0)), if_pos (by omega : (10)%3=1)] <;> omega
  have r4 : y D (10) = 7 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (7) = 7 := by
    unfold swap; rw [if_neg (by omega : ¬((7) = 0)), if_neg (by omega : ¬((7) = 1)), if_neg (by omega : ¬((7) = 2)), if_neg (by omega : ¬((7) = 3))] <;> omega
  have r5x : x D (7) = 4 := by
    unfold x; rw [if_neg (by omega : ¬((7) = 0)), if_neg (by omega : ¬((7) = 1)), if_neg (by omega : ¬((7) = 2)), if_neg (by omega : ¬((7) = 3)), if_neg (by omega : ¬((7) = 4)), if_neg (by omega : ¬((7) = D - 1)), if_neg (by omega : ¬((7) = D)), if_neg (by omega : ¬((7)%3=0)), if_pos (by omega : (7)%3=1)] <;> omega
  have r5 : y D (7) = 4 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (4) = 10 := by
    unfold e; rw [if_neg (by omega : ¬((4) = 0)), if_neg (by omega : ¬((4) = 1)), if_neg (by omega : ¬((4) = 2)), if_pos (by omega : (4)<D-6), if_neg (by omega : ¬((4)%3=0)), if_pos (by omega : (4)%3=1)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_pos hh, a0, a1, r0, r1, r2, r3, r4, r5, r6]
private theorem high9 (D : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) : left D (D - 9) = right D (D - 9) := by
  have l0 : r2 D (D - 9) = D - 7 := by
    unfold r2; rw [if_pos (by omega : (D - 9)+2 < D+1)] <;> omega
  have l1 : zp D (D - 7) = D - 14 := by
    unfold zp; rw [if_neg (by omega : ¬((D - 7) = D)), if_neg (by omega : ¬((D - 7)<7))] <;> omega
  have hh : (D - 14) % 3 = 1 := by omega
  have a0 : li D (D - 14) = D - 11 := by
    unfold li; rw [if_neg (by omega : ¬((D - 14) = D)), if_neg (by omega : ¬((D - 14) = D - 1)), if_neg (by omega : ¬((D - 14) = D - 2)), if_neg (by omega : ¬((D - 14) = D - 3)), if_neg (by omega : ¬((D - 14) = D - 4))] <;> omega
  have a1 : li D (D - 11) = D - 8 := by
    unfold li; rw [if_neg (by omega : ¬((D - 11) = D)), if_neg (by omega : ¬((D - 11) = D - 1)), if_neg (by omega : ¬((D - 11) = D - 2)), if_neg (by omega : ¬((D - 11) = D - 3)), if_neg (by omega : ¬((D - 11) = D - 4))] <;> omega
  have r0 : tid D (D - 9) = D - 8 := by
    unfold tid; rw [if_neg (by omega : ¬((D - 9) = D)), if_neg (by omega : ¬((D - 9) = D - 1)), if_neg (by omega : ¬((D - 9) = D - 2))] <;> omega
  have r1 : e D (D - 8) = D - 2 := by
    unfold e; rw [if_neg (by omega : ¬((D - 8) = 0)), if_neg (by omega : ¬((D - 8) = 1)), if_neg (by omega : ¬((D - 8) = 2)), if_pos (by omega : (D - 8)<D-6), if_neg (by omega : ¬((D - 8)%3=0)), if_pos (by omega : (D - 8)%3=1)] <;> omega
  have r2s : swap (D - 2) = D - 2 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 2) = 0)), if_neg (by omega : ¬((D - 2) = 1)), if_neg (by omega : ¬((D - 2) = 2)), if_neg (by omega : ¬((D - 2) = 3))] <;> omega
  have r2x : x D (D - 2) = D - 5 := by
    unfold x; rw [if_neg (by omega : ¬((D - 2) = 0)), if_neg (by omega : ¬((D - 2) = 1)), if_neg (by omega : ¬((D - 2) = 2)), if_neg (by omega : ¬((D - 2) = 3)), if_neg (by omega : ¬((D - 2) = 4)), if_neg (by omega : ¬((D - 2) = D - 1)), if_neg (by omega : ¬((D - 2) = D)), if_neg (by omega : ¬((D - 2)%3=0)), if_pos (by omega : (D - 2)%3=1)] <;> omega
  have r2 : y D (D - 2) = D - 5 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (D - 5) = D - 5 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 5) = 0)), if_neg (by omega : ¬((D - 5) = 1)), if_neg (by omega : ¬((D - 5) = 2)), if_neg (by omega : ¬((D - 5) = 3))] <;> omega
  have r3x : x D (D - 5) = D - 8 := by
    unfold x; rw [if_neg (by omega : ¬((D - 5) = 0)), if_neg (by omega : ¬((D - 5) = 1)), if_neg (by omega : ¬((D - 5) = 2)), if_neg (by omega : ¬((D - 5) = 3)), if_neg (by omega : ¬((D - 5) = 4)), if_neg (by omega : ¬((D - 5) = D - 1)), if_neg (by omega : ¬((D - 5) = D)), if_neg (by omega : ¬((D - 5)%3=0)), if_pos (by omega : (D - 5)%3=1)] <;> omega
  have r3 : y D (D - 5) = D - 8 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (D - 8) = D - 8 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 8) = 0)), if_neg (by omega : ¬((D - 8) = 1)), if_neg (by omega : ¬((D - 8) = 2)), if_neg (by omega : ¬((D - 8) = 3))] <;> omega
  have r4x : x D (D - 8) = D - 11 := by
    unfold x; rw [if_neg (by omega : ¬((D - 8) = 0)), if_neg (by omega : ¬((D - 8) = 1)), if_neg (by omega : ¬((D - 8) = 2)), if_neg (by omega : ¬((D - 8) = 3)), if_neg (by omega : ¬((D - 8) = 4)), if_neg (by omega : ¬((D - 8) = D - 1)), if_neg (by omega : ¬((D - 8) = D)), if_neg (by omega : ¬((D - 8)%3=0)), if_pos (by omega : (D - 8)%3=1)] <;> omega
  have r4 : y D (D - 8) = D - 11 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (D - 11) = D - 11 := by
    unfold swap; rw [if_neg (by omega : ¬((D - 11) = 0)), if_neg (by omega : ¬((D - 11) = 1)), if_neg (by omega : ¬((D - 11) = 2)), if_neg (by omega : ¬((D - 11) = 3))] <;> omega
  have r5x : x D (D - 11) = D - 14 := by
    unfold x; rw [if_neg (by omega : ¬((D - 11) = 0)), if_neg (by omega : ¬((D - 11) = 1)), if_neg (by omega : ¬((D - 11) = 2)), if_neg (by omega : ¬((D - 11) = 3)), if_neg (by omega : ¬((D - 11) = 4)), if_neg (by omega : ¬((D - 11) = D - 1)), if_neg (by omega : ¬((D - 11) = D)), if_neg (by omega : ¬((D - 11)%3=0)), if_pos (by omega : (D - 11)%3=1)] <;> omega
  have r5 : y D (D - 11) = D - 14 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (D - 14) = D - 8 := by
    unfold e; rw [if_neg (by omega : ¬((D - 14) = 0)), if_neg (by omega : ¬((D - 14) = 1)), if_neg (by omega : ¬((D - 14) = 2)), if_pos (by omega : (D - 14)<D-6), if_neg (by omega : ¬((D - 14)%3=0)), if_pos (by omega : (D - 14)%3=1)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_pos hh, a0, a1, r0, r1, r2, r3, r4, r5, r6]
private theorem mid0 (D i : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) (hl : 10 ≤ i) (hr : i+10 ≤ D) (h : i%3=0) : left D (i) = right D (i) := by
  have l0 : r2 D (i) = i + 2 := by
    unfold r2; rw [if_pos (by omega : (i)+2 < D+1)] <;> omega
  have l1 : zp D (i + 2) = i - 5 := by
    unfold zp; rw [if_neg (by omega : ¬((i + 2) = D)), if_neg (by omega : ¬((i + 2)<7))] <;> omega
  have hh : (i - 5) % 3 = 1 := by omega
  have a0 : li D (i - 5) = i - 2 := by
    unfold li; rw [if_neg (by omega : ¬((i - 5) = D)), if_neg (by omega : ¬((i - 5) = D - 1)), if_neg (by omega : ¬((i - 5) = D - 2)), if_neg (by omega : ¬((i - 5) = D - 3)), if_neg (by omega : ¬((i - 5) = D - 4))] <;> omega
  have a1 : li D (i - 2) = i + 1 := by
    unfold li; rw [if_neg (by omega : ¬((i - 2) = D)), if_neg (by omega : ¬((i - 2) = D - 1)), if_neg (by omega : ¬((i - 2) = D - 2)), if_neg (by omega : ¬((i - 2) = D - 3)), if_neg (by omega : ¬((i - 2) = D - 4))] <;> omega
  have r0 : tid D (i) = i + 1 := by
    unfold tid; rw [if_neg (by omega : ¬((i) = D)), if_neg (by omega : ¬((i) = D - 1)), if_neg (by omega : ¬((i) = D - 2))] <;> omega
  have r1 : e D (i + 1) = i + 7 := by
    unfold e; rw [if_neg (by omega : ¬((i + 1) = 0)), if_neg (by omega : ¬((i + 1) = 1)), if_neg (by omega : ¬((i + 1) = 2)), if_pos (by omega : (i + 1)<D-6), if_neg (by omega : ¬((i + 1)%3=0)), if_pos (by omega : (i + 1)%3=1)] <;> omega
  have r2s : swap (i + 7) = i + 7 := by
    unfold swap; rw [if_neg (by omega : ¬((i + 7) = 0)), if_neg (by omega : ¬((i + 7) = 1)), if_neg (by omega : ¬((i + 7) = 2)), if_neg (by omega : ¬((i + 7) = 3))] <;> omega
  have r2x : x D (i + 7) = i + 4 := by
    unfold x; rw [if_neg (by omega : ¬((i + 7) = 0)), if_neg (by omega : ¬((i + 7) = 1)), if_neg (by omega : ¬((i + 7) = 2)), if_neg (by omega : ¬((i + 7) = 3)), if_neg (by omega : ¬((i + 7) = 4)), if_neg (by omega : ¬((i + 7) = D - 1)), if_neg (by omega : ¬((i + 7) = D)), if_neg (by omega : ¬((i + 7)%3=0)), if_pos (by omega : (i + 7)%3=1)] <;> omega
  have r2 : y D (i + 7) = i + 4 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (i + 4) = i + 4 := by
    unfold swap; rw [if_neg (by omega : ¬((i + 4) = 0)), if_neg (by omega : ¬((i + 4) = 1)), if_neg (by omega : ¬((i + 4) = 2)), if_neg (by omega : ¬((i + 4) = 3))] <;> omega
  have r3x : x D (i + 4) = i + 1 := by
    unfold x; rw [if_neg (by omega : ¬((i + 4) = 0)), if_neg (by omega : ¬((i + 4) = 1)), if_neg (by omega : ¬((i + 4) = 2)), if_neg (by omega : ¬((i + 4) = 3)), if_neg (by omega : ¬((i + 4) = 4)), if_neg (by omega : ¬((i + 4) = D - 1)), if_neg (by omega : ¬((i + 4) = D)), if_neg (by omega : ¬((i + 4)%3=0)), if_pos (by omega : (i + 4)%3=1)] <;> omega
  have r3 : y D (i + 4) = i + 1 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (i + 1) = i + 1 := by
    unfold swap; rw [if_neg (by omega : ¬((i + 1) = 0)), if_neg (by omega : ¬((i + 1) = 1)), if_neg (by omega : ¬((i + 1) = 2)), if_neg (by omega : ¬((i + 1) = 3))] <;> omega
  have r4x : x D (i + 1) = i - 2 := by
    unfold x; rw [if_neg (by omega : ¬((i + 1) = 0)), if_neg (by omega : ¬((i + 1) = 1)), if_neg (by omega : ¬((i + 1) = 2)), if_neg (by omega : ¬((i + 1) = 3)), if_neg (by omega : ¬((i + 1) = 4)), if_neg (by omega : ¬((i + 1) = D - 1)), if_neg (by omega : ¬((i + 1) = D)), if_neg (by omega : ¬((i + 1)%3=0)), if_pos (by omega : (i + 1)%3=1)] <;> omega
  have r4 : y D (i + 1) = i - 2 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (i - 2) = i - 2 := by
    unfold swap; rw [if_neg (by omega : ¬((i - 2) = 0)), if_neg (by omega : ¬((i - 2) = 1)), if_neg (by omega : ¬((i - 2) = 2)), if_neg (by omega : ¬((i - 2) = 3))] <;> omega
  have r5x : x D (i - 2) = i - 5 := by
    unfold x; rw [if_neg (by omega : ¬((i - 2) = 0)), if_neg (by omega : ¬((i - 2) = 1)), if_neg (by omega : ¬((i - 2) = 2)), if_neg (by omega : ¬((i - 2) = 3)), if_neg (by omega : ¬((i - 2) = 4)), if_neg (by omega : ¬((i - 2) = D - 1)), if_neg (by omega : ¬((i - 2) = D)), if_neg (by omega : ¬((i - 2)%3=0)), if_pos (by omega : (i - 2)%3=1)] <;> omega
  have r5 : y D (i - 2) = i - 5 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (i - 5) = i + 1 := by
    unfold e; rw [if_neg (by omega : ¬((i - 5) = 0)), if_neg (by omega : ¬((i - 5) = 1)), if_neg (by omega : ¬((i - 5) = 2)), if_pos (by omega : (i - 5)<D-6), if_neg (by omega : ¬((i - 5)%3=0)), if_pos (by omega : (i - 5)%3=1)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_pos hh, a0, a1, r0, r1, r2, r3, r4, r5, r6]
private theorem mid1 (D i : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) (hl : 10 ≤ i) (hr : i+10 ≤ D) (h : i%3=1) : left D (i) = right D (i) := by
  have l0 : r2 D (i) = i + 2 := by
    unfold r2; rw [if_pos (by omega : (i)+2 < D+1)] <;> omega
  have l1 : zp D (i + 2) = i - 5 := by
    unfold zp; rw [if_neg (by omega : ¬((i + 2) = D)), if_neg (by omega : ¬((i + 2)<7))] <;> omega
  have hh : (i - 5) % 3 ≠ 1 := by omega
  have a0 : li D (i - 5) = i - 2 := by
    unfold li; rw [if_neg (by omega : ¬((i - 5) = D)), if_neg (by omega : ¬((i - 5) = D - 1)), if_neg (by omega : ¬((i - 5) = D - 2)), if_neg (by omega : ¬((i - 5) = D - 3)), if_neg (by omega : ¬((i - 5) = D - 4))] <;> omega
  have a1 : li D (i - 2) = i + 1 := by
    unfold li; rw [if_neg (by omega : ¬((i - 2) = D)), if_neg (by omega : ¬((i - 2) = D - 1)), if_neg (by omega : ¬((i - 2) = D - 2)), if_neg (by omega : ¬((i - 2) = D - 3)), if_neg (by omega : ¬((i - 2) = D - 4))] <;> omega
  have a2 : li D (i + 1) = i + 4 := by
    unfold li; rw [if_neg (by omega : ¬((i + 1) = D)), if_neg (by omega : ¬((i + 1) = D - 1)), if_neg (by omega : ¬((i + 1) = D - 2)), if_neg (by omega : ¬((i + 1) = D - 3)), if_neg (by omega : ¬((i + 1) = D - 4))] <;> omega
  have r0 : tid D (i) = i + 1 := by
    unfold tid; rw [if_neg (by omega : ¬((i) = D)), if_neg (by omega : ¬((i) = D - 1)), if_neg (by omega : ¬((i) = D - 2))] <;> omega
  have r1 : e D (i + 1) = i + 5 := by
    unfold e; rw [if_neg (by omega : ¬((i + 1) = 0)), if_neg (by omega : ¬((i + 1) = 1)), if_neg (by omega : ¬((i + 1) = 2)), if_pos (by omega : (i + 1)<D-6), if_neg (by omega : ¬((i + 1)%3=0)), if_neg (by omega : ¬((i + 1)%3=1))] <;> omega
  have r2s : swap (i + 5) = i + 5 := by
    unfold swap; rw [if_neg (by omega : ¬((i + 5) = 0)), if_neg (by omega : ¬((i + 5) = 1)), if_neg (by omega : ¬((i + 5) = 2)), if_neg (by omega : ¬((i + 5) = 3))] <;> omega
  have r2x : x D (i + 5) = i + 4 := by
    unfold x; rw [if_neg (by omega : ¬((i + 5) = 0)), if_neg (by omega : ¬((i + 5) = 1)), if_neg (by omega : ¬((i + 5) = 2)), if_neg (by omega : ¬((i + 5) = 3)), if_neg (by omega : ¬((i + 5) = 4)), if_neg (by omega : ¬((i + 5) = D - 1)), if_neg (by omega : ¬((i + 5) = D)), if_pos (by omega : (i + 5)%3=0)] <;> omega
  have r2 : y D (i + 5) = i + 4 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (i + 4) = i + 4 := by
    unfold swap; rw [if_neg (by omega : ¬((i + 4) = 0)), if_neg (by omega : ¬((i + 4) = 1)), if_neg (by omega : ¬((i + 4) = 2)), if_neg (by omega : ¬((i + 4) = 3))] <;> omega
  have r3x : x D (i + 4) = i + 2 := by
    unfold x; rw [if_neg (by omega : ¬((i + 4) = 0)), if_neg (by omega : ¬((i + 4) = 1)), if_neg (by omega : ¬((i + 4) = 2)), if_neg (by omega : ¬((i + 4) = 3)), if_neg (by omega : ¬((i + 4) = 4)), if_neg (by omega : ¬((i + 4) = D - 1)), if_neg (by omega : ¬((i + 4) = D)), if_neg (by omega : ¬((i + 4)%3=0)), if_neg (by omega : ¬((i + 4)%3=1))] <;> omega
  have r3 : y D (i + 4) = i + 2 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (i + 2) = i + 2 := by
    unfold swap; rw [if_neg (by omega : ¬((i + 2) = 0)), if_neg (by omega : ¬((i + 2) = 1)), if_neg (by omega : ¬((i + 2) = 2)), if_neg (by omega : ¬((i + 2) = 3))] <;> omega
  have r4x : x D (i + 2) = i + 1 := by
    unfold x; rw [if_neg (by omega : ¬((i + 2) = 0)), if_neg (by omega : ¬((i + 2) = 1)), if_neg (by omega : ¬((i + 2) = 2)), if_neg (by omega : ¬((i + 2) = 3)), if_neg (by omega : ¬((i + 2) = 4)), if_neg (by omega : ¬((i + 2) = D - 1)), if_neg (by omega : ¬((i + 2) = D)), if_pos (by omega : (i + 2)%3=0)] <;> omega
  have r4 : y D (i + 2) = i + 1 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (i + 1) = i + 1 := by
    unfold swap; rw [if_neg (by omega : ¬((i + 1) = 0)), if_neg (by omega : ¬((i + 1) = 1)), if_neg (by omega : ¬((i + 1) = 2)), if_neg (by omega : ¬((i + 1) = 3))] <;> omega
  have r5x : x D (i + 1) = i - 1 := by
    unfold x; rw [if_neg (by omega : ¬((i + 1) = 0)), if_neg (by omega : ¬((i + 1) = 1)), if_neg (by omega : ¬((i + 1) = 2)), if_neg (by omega : ¬((i + 1) = 3)), if_neg (by omega : ¬((i + 1) = 4)), if_neg (by omega : ¬((i + 1) = D - 1)), if_neg (by omega : ¬((i + 1) = D)), if_neg (by omega : ¬((i + 1)%3=0)), if_neg (by omega : ¬((i + 1)%3=1))] <;> omega
  have r5 : y D (i + 1) = i - 1 := (congrArg (x D) r5s).trans r5x
  have r6 : e D (i - 1) = i + 4 := by
    unfold e; rw [if_neg (by omega : ¬((i - 1) = 0)), if_neg (by omega : ¬((i - 1) = 1)), if_neg (by omega : ¬((i - 1) = 2)), if_pos (by omega : (i - 1)<D-6), if_pos (by omega : (i - 1)%3=0)] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_neg hh, a0, a1, a2, r0, r1, r2, r3, r4, r5, r6]
private theorem mid2 (D i : ℕ) (hD : 42 ≤ D) (h0 : D % 3 = 0) (hl : 10 ≤ i) (hr : i+10 ≤ D) (h : i%3=2) : left D (i) = right D (i) := by
  have l0 : r2 D (i) = i + 2 := by
    unfold r2; rw [if_pos (by omega : (i)+2 < D+1)] <;> omega
  have l1 : zp D (i + 2) = i - 5 := by
    unfold zp; rw [if_neg (by omega : ¬((i + 2) = D)), if_neg (by omega : ¬((i + 2)<7))] <;> omega
  have hh : (i - 5) % 3 ≠ 1 := by omega
  have a0 : li D (i - 5) = i - 2 := by
    unfold li; rw [if_neg (by omega : ¬((i - 5) = D)), if_neg (by omega : ¬((i - 5) = D - 1)), if_neg (by omega : ¬((i - 5) = D - 2)), if_neg (by omega : ¬((i - 5) = D - 3)), if_neg (by omega : ¬((i - 5) = D - 4))] <;> omega
  have a1 : li D (i - 2) = i + 1 := by
    unfold li; rw [if_neg (by omega : ¬((i - 2) = D)), if_neg (by omega : ¬((i - 2) = D - 1)), if_neg (by omega : ¬((i - 2) = D - 2)), if_neg (by omega : ¬((i - 2) = D - 3)), if_neg (by omega : ¬((i - 2) = D - 4))] <;> omega
  have a2 : li D (i + 1) = i + 4 := by
    unfold li; rw [if_neg (by omega : ¬((i + 1) = D)), if_neg (by omega : ¬((i + 1) = D - 1)), if_neg (by omega : ¬((i + 1) = D - 2)), if_neg (by omega : ¬((i + 1) = D - 3)), if_neg (by omega : ¬((i + 1) = D - 4))] <;> omega
  have r0 : tid D (i) = i + 1 := by
    unfold tid; rw [if_neg (by omega : ¬((i) = D)), if_neg (by omega : ¬((i) = D - 1)), if_neg (by omega : ¬((i) = D - 2))] <;> omega
  have r1 : e D (i + 1) = i + 6 := by
    unfold e; rw [if_neg (by omega : ¬((i + 1) = 0)), if_neg (by omega : ¬((i + 1) = 1)), if_neg (by omega : ¬((i + 1) = 2)), if_pos (by omega : (i + 1)<D-6), if_pos (by omega : (i + 1)%3=0)] <;> omega
  have r2s : swap (i + 6) = i + 6 := by
    unfold swap; rw [if_neg (by omega : ¬((i + 6) = 0)), if_neg (by omega : ¬((i + 6) = 1)), if_neg (by omega : ¬((i + 6) = 2)), if_neg (by omega : ¬((i + 6) = 3))] <;> omega
  have r2x : x D (i + 6) = i + 4 := by
    unfold x; rw [if_neg (by omega : ¬((i + 6) = 0)), if_neg (by omega : ¬((i + 6) = 1)), if_neg (by omega : ¬((i + 6) = 2)), if_neg (by omega : ¬((i + 6) = 3)), if_neg (by omega : ¬((i + 6) = 4)), if_neg (by omega : ¬((i + 6) = D - 1)), if_neg (by omega : ¬((i + 6) = D)), if_neg (by omega : ¬((i + 6)%3=0)), if_neg (by omega : ¬((i + 6)%3=1))] <;> omega
  have r2 : y D (i + 6) = i + 4 := (congrArg (x D) r2s).trans r2x
  have r3s : swap (i + 4) = i + 4 := by
    unfold swap; rw [if_neg (by omega : ¬((i + 4) = 0)), if_neg (by omega : ¬((i + 4) = 1)), if_neg (by omega : ¬((i + 4) = 2)), if_neg (by omega : ¬((i + 4) = 3))] <;> omega
  have r3x : x D (i + 4) = i + 3 := by
    unfold x; rw [if_neg (by omega : ¬((i + 4) = 0)), if_neg (by omega : ¬((i + 4) = 1)), if_neg (by omega : ¬((i + 4) = 2)), if_neg (by omega : ¬((i + 4) = 3)), if_neg (by omega : ¬((i + 4) = 4)), if_neg (by omega : ¬((i + 4) = D - 1)), if_neg (by omega : ¬((i + 4) = D)), if_pos (by omega : (i + 4)%3=0)] <;> omega
  have r3 : y D (i + 4) = i + 3 := (congrArg (x D) r3s).trans r3x
  have r4s : swap (i + 3) = i + 3 := by
    unfold swap; rw [if_neg (by omega : ¬((i + 3) = 0)), if_neg (by omega : ¬((i + 3) = 1)), if_neg (by omega : ¬((i + 3) = 2)), if_neg (by omega : ¬((i + 3) = 3))] <;> omega
  have r4x : x D (i + 3) = i + 1 := by
    unfold x; rw [if_neg (by omega : ¬((i + 3) = 0)), if_neg (by omega : ¬((i + 3) = 1)), if_neg (by omega : ¬((i + 3) = 2)), if_neg (by omega : ¬((i + 3) = 3)), if_neg (by omega : ¬((i + 3) = 4)), if_neg (by omega : ¬((i + 3) = D - 1)), if_neg (by omega : ¬((i + 3) = D)), if_neg (by omega : ¬((i + 3)%3=0)), if_neg (by omega : ¬((i + 3)%3=1))] <;> omega
  have r4 : y D (i + 3) = i + 1 := (congrArg (x D) r4s).trans r4x
  have r5s : swap (i + 1) = i + 1 := by
    unfold swap; rw [if_neg (by omega : ¬((i + 1) = 0)), if_neg (by omega : ¬((i + 1) = 1)), if_neg (by omega : ¬((i + 1) = 2)), if_neg (by omega : ¬((i + 1) = 3))] <;> omega
  have r5x : x D (i + 1) = i := by
    unfold x; rw [if_neg (by omega : ¬((i + 1) = 0)), if_neg (by omega : ¬((i + 1) = 1)), if_neg (by omega : ¬((i + 1) = 2)), if_neg (by omega : ¬((i + 1) = 3)), if_neg (by omega : ¬((i + 1) = 4)), if_neg (by omega : ¬((i + 1) = D - 1)), if_neg (by omega : ¬((i + 1) = D)), if_pos (by omega : (i + 1)%3=0)] <;> omega
  have r5 : y D (i + 1) = i := (congrArg (x D) r5s).trans r5x
  have r6 : e D (i) = i + 4 := by
    unfold e; rw [if_neg (by omega : ¬((i) = 0)), if_neg (by omega : ¬((i) = 1)), if_neg (by omega : ¬((i) = 2)), if_pos (by omega : (i)<D-6), if_neg (by omega : ¬((i)%3=0)), if_neg (by omega : ¬((i)%3=1))] <;> omega
  unfold left right
  dsimp only
  rw [l0, l1, if_neg hh, a0, a1, a2, r0, r1, r2, r3, r4, r5, r6]
set_option maxHeartbeats 2000000 in
theorem finite_core :
    (List.range 42).all (fun D =>
      (List.range (D+1)).all (fun i =>
        if 12≤D ∧ D%3=0 then left D i == right D i else true)) = true := by
  decide +kernel

theorem core (D i : ℕ) (hD : 12≤D) (h0 : D%3=0) (hi : i≤D) :
    left D i=right D i := by
  by_cases hs : D < 42
  · have d := List.all_eq_true.mp finite_core D (List.mem_range.mpr hs)
    have z := List.all_eq_true.mp d i (List.mem_range.mpr (by omega))
    simpa [hD,h0] using z
  · have hd : 42 ≤ D := by omega
    by_cases hl : i < 10
    · interval_cases i
      · exact low0 D hd h0
      · exact low1 D hd h0
      · exact low2 D hd h0
      · exact low3 D hd h0
      · exact low4 D hd h0
      · exact low5 D hd h0
      · exact low6 D hd h0
      · exact low7 D hd h0
      · exact low8 D hd h0
      · exact low9 D hd h0
    · by_cases hr : D-i < 10
      · obtain ⟨j, hj, he⟩ : ∃ j<10, i=D-j := ⟨D-i,hr,by omega⟩
        rw [he]
        interval_cases j
        · exact high0 D hd h0
        · exact high1 D hd h0
        · exact high2 D hd h0
        · exact high3 D hd h0
        · exact high4 D hd h0
        · exact high5 D hd h0
        · exact high6 D hd h0
        · exact high7 D hd h0
        · exact high8 D hd h0
        · exact high9 D hd h0
      · have hm := Nat.mod_lt i (by decide : 0<3)
        interval_cases h : i%3
        · exact mid0 D i hd h0 (by omega) (by omega) h
        · exact mid1 D i hd h0 (by omega) (by omega) h
        · exact mid2 D i hd h0 (by omega) (by omega) h
#print axioms core
end FourY531
