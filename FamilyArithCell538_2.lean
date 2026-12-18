import FamilyArithDefs538
namespace FamilyArith538
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part2 (h i : ℕ) (hh : 5≤h) (hi : i≤3*h) (b1 : ¬ (i = 0)) (b29 : (i = 1)) :
    e h (m2 h (rp2 h (lm h (e h (e h i))))) = xp h i := by
  have v30 : e h i = 5 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_pos b29]
  rw [v30]
  have b31 : ¬ (5 = 0) := by clear b1 b29; omega
  have b32 : ¬ (5 = 1) := by clear b1 b29 b31; omega
  have b33 : ¬ (5 = 2) := by clear b1 b29 b31 b32; omega
  have b34 : (5 < ((3 * h) - 6)) := by clear b1 b29 b31 b32 b33; omega
  have b35 : ¬ ((5 % 3) = 0) := by clear b1 b29 b31 b32 b33 b34; omega
  have b36 : ¬ ((5 % 3) = 1) := by clear b1 b29 b31 b32 b33 b34 b35; omega
  have v37 : e h 5 = (5 + 4) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_pos b29,if_neg b31,if_neg b32,if_neg b33,if_pos b34,if_neg b35,if_neg b36]
  rw [v37]
  have b38 : ¬ (((5 + 4) % 3) = 1) := by clear b1 b29 b31 b32 b33 b34 b35 b36; omega
  have b39 : ¬ ((5 + 4) = 0) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38; omega
  have b40 : ¬ ((5 + 4) = (3 * h)) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39; omega
  have b41 : ¬ ((5 + 4) = ((3 * h) - 1)) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40; omega
  have b42 : ¬ (((5 + 4) % 3) = 2) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41; omega
  have b43 : ¬ (((((2 * h) + 1) - ((5 + 4) / 3)) + (h + 3)) < ((2 * h) + 1)) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41 b42; omega
  have b44 : ¬ ((((((2 * h) + 1) - ((5 + 4) / 3)) + (h + 3)) - ((2 * h) + 1)) = 0) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41 b42; omega
  have b45 : ¬ ((((((2 * h) + 1) - ((5 + 4) / 3)) + (h + 3)) - ((2 * h) + 1)) = 1) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41 b42 b43 b44; omega
  have b46 : ((((((2 * h) + 1) - ((5 + 4) / 3)) + (h + 3)) - ((2 * h) + 1)) < (h + 1)) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41 b42 b44 b45; omega
  have v47 : lm h (5 + 4) = ((3 * (h - (((((2 * h) + 1) - ((5 + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_pos b29,if_neg b31,if_neg b32,if_neg b33,if_pos b34,if_neg b35,if_neg b36,if_neg b38,if_neg b39,if_neg b40,if_neg b41,if_neg b42,if_neg b43,if_neg b44,if_neg b45,if_pos b46]
  rw [v47]
  have b48 : (((3 * (h - (((((2 * h) + 1) - ((5 + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) < ((3 * h) - 1)) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41 b42 b44 b45; omega
  have v49 : rp2 h ((3 * (h - (((((2 * h) + 1) - ((5 + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) = (((3 * (h - (((((2 * h) + 1) - ((5 + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_pos b29,if_neg b31,if_neg b32,if_neg b33,if_pos b34,if_neg b35,if_neg b36,if_neg b38,if_neg b39,if_neg b40,if_neg b41,if_neg b42,if_neg b43,if_neg b44,if_neg b45,if_pos b46,if_pos b48]
  rw [v49]
  have b50 : ¬ ((((3 * (h - (((((2 * h) + 1) - ((5 + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) = (3 * h)) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41 b42 b43 b44 b45 b46 b48; omega
  have b51 : ¬ ((((3 * (h - (((((2 * h) + 1) - ((5 + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) < 2) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41 b42 b43 b44 b45 b46 b48 b50; omega
  have v52 : m2 h (((3 * (h - (((((2 * h) + 1) - ((5 + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) = ((((3 * (h - (((((2 * h) + 1) - ((5 + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_pos b29,if_neg b31,if_neg b32,if_neg b33,if_pos b34,if_neg b35,if_neg b36,if_neg b38,if_neg b39,if_neg b40,if_neg b41,if_neg b42,if_neg b43,if_neg b44,if_neg b45,if_pos b46,if_pos b48,if_neg b50,if_neg b51]
  rw [v52]
  have b53 : ¬ (((((3 * (h - (((((2 * h) + 1) - ((5 + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = 0) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41 b42 b43 b44 b45 b46 b48 b50 b51; omega
  have b54 : ¬ (((((3 * (h - (((((2 * h) + 1) - ((5 + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = 1) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41 b42 b43 b44 b45 b46 b48 b50 b51 b53; omega
  have b55 : (((((3 * (h - (((((2 * h) + 1) - ((5 + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = 2) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41 b42 b44 b45 b46 b48 b50 b51 b53 b54; omega
  have v56 : e h ((((3 * (h - (((((2 * h) + 1) - ((5 + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = 6 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_pos b29,if_neg b31,if_neg b32,if_neg b33,if_pos b34,if_neg b35,if_neg b36,if_neg b38,if_neg b39,if_neg b40,if_neg b41,if_neg b42,if_neg b43,if_neg b44,if_neg b45,if_pos b46,if_pos b48,if_neg b50,if_neg b51,if_neg b53,if_neg b54,if_pos b55]
  rw [v56]
  have b57 : ((i % 3) = 1) := by clear b1 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41 b42 b43 b44 b45 b46 b48 b50 b51 b53 b54 b55; omega
  have b58 : ¬ (((2 * h) - 3) = 0) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41 b42 b43 b44 b45 b46 b48 b50 b51 b53 b54 b55 b57; omega
  have b59 : ¬ (((2 * h) - 3) = 1) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41 b42 b43 b44 b45 b46 b48 b50 b51 b53 b54 b55 b57 b58; omega
  have b60 : ¬ (((2 * h) - 3) = 2) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41 b42 b43 b44 b45 b46 b48 b50 b51 b53 b54 b55 b57 b58 b59; omega
  have b61 : ((((2 * h) - 3) % 2) = 1) := by clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41 b42 b43 b44 b45 b46 b48 b50 b51 b53 b54 b55 b57 b58 b59 b60; omega
  have v62 : xp h i = (3 * (h - ((((2 * h) - 3) - 1) / 2))) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_pos b29,if_neg b31,if_neg b32,if_neg b33,if_pos b34,if_neg b35,if_neg b36,if_neg b38,if_neg b39,if_neg b40,if_neg b41,if_neg b42,if_neg b43,if_neg b44,if_neg b45,if_pos b46,if_pos b48,if_neg b50,if_neg b51,if_neg b53,if_neg b54,if_pos b55,if_pos b57,if_neg b58,if_neg b59,if_neg b60,if_pos b61]
  rw [v62]
  all_goals (clear b1 b29 b31 b32 b33 b34 b35 b36 b38 b39 b40 b41 b42 b43 b44 b45 b46 b48 b50 b51 b53 b54 b55 b57 b58 b59 b60 b61; omega)
end FamilyArith538
