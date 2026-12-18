import FamilyArithDefs538
namespace FamilyArith538
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part1 (h i : ℕ) (hh : 5≤h) (hi : i≤3*h) (b1 : (i = 0)) :
    e h (m2 h (rp2 h (lm h (e h (e h i))))) = xp h i := by
  have v2 : e h i = 7 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_pos b1]
  rw [v2]
  have b3 : ¬ (7 = 0) := by clear b1; omega
  have b4 : ¬ (7 = 1) := by clear b1 b3; omega
  have b5 : ¬ (7 = 2) := by clear b1 b3 b4; omega
  have b6 : (7 < ((3 * h) - 6)) := by clear b1 b3 b4 b5; omega
  have b7 : ¬ ((7 % 3) = 0) := by clear b1 b3 b4 b5 b6; omega
  have b8 : ((7 % 3) = 1) := by clear b1 b3 b4 b5 b6 b7; omega
  have v9 : e h 7 = (7 + 6) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_pos b1,if_neg b3,if_neg b4,if_neg b5,if_pos b6,if_neg b7,if_pos b8]
  rw [v9]
  have b10 : (((7 + 6) % 3) = 1) := by clear b1 b3 b4 b5 b6 b7 b8; omega
  have b11 : ¬ ((7 + 6) = 1) := by clear b1 b3 b4 b5 b6 b7 b8 b10; omega
  have b12 : (((h - (((7 + 6) - 1) / 3)) + 3) < h) := by clear b1 b3 b4 b5 b6 b7 b8 b10 b11; omega
  have b13 : ¬ (((h - (((7 + 6) - 1) / 3)) + 3) = 0) := by clear b1 b3 b4 b5 b6 b7 b8 b10 b11 b12; omega
  have v14 : lm h (7 + 6) = ((3 * (h - ((h - (((7 + 6) - 1) / 3)) + 3))) + 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_pos b1,if_neg b3,if_neg b4,if_neg b5,if_pos b6,if_neg b7,if_pos b8,if_pos b10,if_neg b11,if_pos b12,if_neg b13]
  rw [v14]
  have b15 : (((3 * (h - ((h - (((7 + 6) - 1) / 3)) + 3))) + 1) < ((3 * h) - 1)) := by clear b1 b3 b4 b5 b6 b7 b8 b10 b11 b13; omega
  have v16 : rp2 h ((3 * (h - ((h - (((7 + 6) - 1) / 3)) + 3))) + 1) = (((3 * (h - ((h - (((7 + 6) - 1) / 3)) + 3))) + 1) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_pos b1,if_neg b3,if_neg b4,if_neg b5,if_pos b6,if_neg b7,if_pos b8,if_pos b10,if_neg b11,if_pos b12,if_neg b13,if_pos b15]
  rw [v16]
  have b17 : ¬ ((((3 * (h - ((h - (((7 + 6) - 1) / 3)) + 3))) + 1) + 2) = (3 * h)) := by clear b1 b3 b4 b5 b6 b7 b8 b10 b11 b13 b15; omega
  have b18 : ¬ ((((3 * (h - ((h - (((7 + 6) - 1) / 3)) + 3))) + 1) + 2) < 2) := by clear b1 b3 b4 b5 b6 b7 b8 b10 b11 b12 b13 b15 b17; omega
  have v19 : m2 h (((3 * (h - ((h - (((7 + 6) - 1) / 3)) + 3))) + 1) + 2) = ((((3 * (h - ((h - (((7 + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_pos b1,if_neg b3,if_neg b4,if_neg b5,if_pos b6,if_neg b7,if_pos b8,if_pos b10,if_neg b11,if_pos b12,if_neg b13,if_pos b15,if_neg b17,if_neg b18]
  rw [v19]
  have b20 : ¬ (((((3 * (h - ((h - (((7 + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) = 0) := by clear b1 b3 b4 b5 b6 b7 b8 b10 b11 b12 b13 b15 b17 b18; omega
  have b21 : ¬ (((((3 * (h - ((h - (((7 + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) = 1) := by clear b1 b3 b4 b5 b6 b7 b8 b10 b11 b13 b15 b17 b18 b20; omega
  have b22 : ¬ (((((3 * (h - ((h - (((7 + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) = 2) := by clear b1 b3 b4 b5 b6 b7 b8 b10 b11 b12 b13 b15 b17 b18 b20 b21; omega
  have b23 : (((((3 * (h - ((h - (((7 + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) < ((3 * h) - 6)) := by clear b1 b3 b4 b5 b6 b7 b8 b10 b11 b12 b13 b15 b17 b18 b20 b22; omega
  have b24 : ¬ ((((((3 * (h - ((h - (((7 + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) % 3) = 0) := by clear b1 b3 b4 b5 b6 b7 b8 b10 b11 b12 b13 b15 b17 b18 b20 b21 b22 b23; omega
  have b25 : ((((((3 * (h - ((h - (((7 + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) % 3) = 1) := by clear b1 b3 b4 b5 b6 b7 b8 b10 b11 b12 b13 b15 b17 b18 b20 b21 b22 b23 b24; omega
  have v26 : e h ((((3 * (h - ((h - (((7 + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) = (((((3 * (h - ((h - (((7 + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) + 6) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_pos b1,if_neg b3,if_neg b4,if_neg b5,if_pos b6,if_neg b7,if_pos b8,if_pos b10,if_neg b11,if_pos b12,if_neg b13,if_pos b15,if_neg b17,if_neg b18,if_neg b20,if_neg b21,if_neg b22,if_pos b23,if_neg b24,if_pos b25]
  rw [v26]
  have b27 : ¬ ((h - 3) = 0) := by clear b1 b3 b4 b5 b6 b7 b8 b10 b11 b12 b13 b15 b17 b18 b20 b21 b22 b23 b24 b25; omega
  have v28 : xp h i = ((3 * (h - (h - 3))) + 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_pos b1,if_neg b3,if_neg b4,if_neg b5,if_pos b6,if_neg b7,if_pos b8,if_pos b10,if_neg b11,if_pos b12,if_neg b13,if_pos b15,if_neg b17,if_neg b18,if_neg b20,if_neg b21,if_neg b22,if_pos b23,if_neg b24,if_pos b25,if_neg b27]
  rw [v28]
  all_goals (clear b1 b3 b4 b5 b6 b7 b8 b10 b11 b12 b13 b15 b17 b18 b20 b22 b23 b24 b25 b27; omega)
end FamilyArith538
