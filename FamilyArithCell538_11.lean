import FamilyArithDefs538
namespace FamilyArith538
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part11 (h i : ℕ) (hh : 5≤h) (hi : i≤3*h) (b1 : ¬ (i = 0)) (b29 : ¬ (i = 1)) (b63 : ¬ (i = 2)) (b103 : ¬ (i < ((3 * h) - 6))) (b359 : ¬ (i = ((3 * h) - 6))) (b403 : ¬ (i = ((3 * h) - 5))) (b437 : ¬ (i = ((3 * h) - 4))) (b474 : ¬ (i = ((3 * h) - 3))) (b508 : (i = ((3 * h) - 2))) :
    e h (m2 h (rp2 h (lm h (e h (e h i))))) = xp h i := by
  have v509 : e h i = 3 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_pos b508]
  rw [v509]
  have b510 : ¬ (3 = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508; omega
  have b511 : ¬ (3 = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b510; omega
  have b512 : ¬ (3 = 2) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b510 b511; omega
  have b513 : (3 < ((3 * h) - 6)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b510 b511 b512; omega
  have b514 : ((3 % 3) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b510 b511 b512 b513; omega
  have v515 : e h 3 = (3 + 5) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_pos b508,if_neg b510,if_neg b511,if_neg b512,if_pos b513,if_pos b514]
  rw [v515]
  have b516 : ¬ (((3 + 5) % 3) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b510 b511 b512 b513 b514; omega
  have b517 : ¬ ((3 + 5) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b510 b511 b512 b513 b514 b516; omega
  have b518 : ¬ ((3 + 5) = (3 * h)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b510 b511 b512 b513 b514 b516 b517; omega
  have b519 : ¬ ((3 + 5) = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b510 b511 b512 b513 b514 b516 b517 b518; omega
  have b520 : (((3 + 5) % 3) = 2) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b510 b511 b512 b513 b514 b516 b517 b518 b519; omega
  have b521 : ¬ (((h - (((3 + 5) - 2) / 3)) + (h + 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b510 b511 b512 b513 b514 b516 b517 b518 b519 b520; omega
  have b522 : ((((h - (((3 + 5) - 2) / 3)) + (h + 3)) - ((2 * h) + 1)) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b510 b511 b512 b513 b514 b516 b517 b518 b519 b520; omega
  have v523 : lm h (3 + 5) = 0 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_pos b508,if_neg b510,if_neg b511,if_neg b512,if_pos b513,if_pos b514,if_neg b516,if_neg b517,if_neg b518,if_neg b519,if_pos b520,if_neg b521,if_pos b522]
  rw [v523]
  have b524 : (0 < ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b510 b511 b512 b513 b514 b516 b517 b518 b519 b520 b521 b522; omega
  have v525 : rp2 h 0 = (0 + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_pos b508,if_neg b510,if_neg b511,if_neg b512,if_pos b513,if_pos b514,if_neg b516,if_neg b517,if_neg b518,if_neg b519,if_pos b520,if_neg b521,if_pos b522,if_pos b524]
  rw [v525]
  have b526 : ¬ ((0 + 2) = (3 * h)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b510 b511 b512 b513 b514 b516 b517 b518 b519 b520 b521 b522 b524; omega
  have b527 : ¬ ((0 + 2) < 2) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b510 b511 b512 b513 b514 b516 b517 b518 b519 b520 b521 b522 b524 b526; omega
  have v528 : m2 h (0 + 2) = ((0 + 2) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_pos b508,if_neg b510,if_neg b511,if_neg b512,if_pos b513,if_pos b514,if_neg b516,if_neg b517,if_neg b518,if_neg b519,if_pos b520,if_neg b521,if_pos b522,if_pos b524,if_neg b526,if_neg b527]
  rw [v528]
  have b529 : (((0 + 2) - 2) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b510 b511 b512 b513 b514 b516 b517 b518 b519 b520 b521 b522 b524 b526 b527; omega
  have v530 : e h ((0 + 2) - 2) = 7 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_pos b508,if_neg b510,if_neg b511,if_neg b512,if_pos b513,if_pos b514,if_neg b516,if_neg b517,if_neg b518,if_neg b519,if_pos b520,if_neg b521,if_pos b522,if_pos b524,if_neg b526,if_neg b527,if_pos b529]
  rw [v530]
  have b531 : ((i % 3) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b510 b511 b512 b513 b514 b516 b517 b518 b519 b520 b521 b522 b524 b526 b527 b529; omega
  have b532 : (((h - ((i - 1) / 3)) + (h - 3)) < h) := by clear b29 b63 b103 b359 b403 b437 b474 b510 b511 b512 b513 b514 b516 b517 b518 b519 b520 b521 b522 b524 b526 b527 b529 b531; omega
  have b533 : ¬ (((h - ((i - 1) / 3)) + (h - 3)) = 0) := by clear b29 b63 b103 b359 b403 b437 b474 b510 b511 b512 b513 b514 b516 b517 b518 b519 b520 b521 b522 b524 b526 b527 b529 b531 b532; omega
  have v534 : xp h i = ((3 * (h - ((h - ((i - 1) / 3)) + (h - 3)))) + 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_pos b508,if_neg b510,if_neg b511,if_neg b512,if_pos b513,if_pos b514,if_neg b516,if_neg b517,if_neg b518,if_neg b519,if_pos b520,if_neg b521,if_pos b522,if_pos b524,if_neg b526,if_neg b527,if_pos b529,if_pos b531,if_pos b532,if_neg b533]
  rw [v534]
  all_goals (clear b29 b63 b103 b359 b403 b437 b474 b510 b511 b512 b513 b514 b516 b517 b518 b519 b520 b521 b522 b524 b526 b527 b529 b531 b533; omega)
end FamilyArith538
