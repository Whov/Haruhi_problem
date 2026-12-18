import FamilyArithDefs538
namespace FamilyArith538
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part9 (h i : ℕ) (hh : 5≤h) (hi : i≤3*h) (b1 : ¬ (i = 0)) (b29 : ¬ (i = 1)) (b63 : ¬ (i = 2)) (b103 : ¬ (i < ((3 * h) - 6))) (b359 : ¬ (i = ((3 * h) - 6))) (b403 : ¬ (i = ((3 * h) - 5))) (b437 : (i = ((3 * h) - 4))) :
    e h (m2 h (rp2 h (lm h (e h (e h i))))) = xp h i := by
  have v438 : e h i = ((3 * h) - 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_pos b437]
  rw [v438]
  have b439 : ¬ (((3 * h) - 1) = 0) := by clear b1 b29 b63 b103 b359 b403 b437; omega
  have b440 : ¬ (((3 * h) - 1) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b439; omega
  have b441 : ¬ (((3 * h) - 1) = 2) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440; omega
  have b442 : ¬ (((3 * h) - 1) < ((3 * h) - 6)) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441; omega
  have b443 : ¬ (((3 * h) - 1) = ((3 * h) - 6)) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442; omega
  have b444 : ¬ (((3 * h) - 1) = ((3 * h) - 5)) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443; omega
  have b445 : ¬ (((3 * h) - 1) = ((3 * h) - 4)) := by clear b1 b29 b63 b103 b359 b403 b439 b440 b441 b442 b443 b444; omega
  have b446 : ¬ (((3 * h) - 1) = ((3 * h) - 3)) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445; omega
  have b447 : ¬ (((3 * h) - 1) = ((3 * h) - 2)) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445 b446; omega
  have b448 : (((3 * h) - 1) = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445 b446 b447; omega
  have v449 : e h ((3 * h) - 1) = 4 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_pos b437,if_neg b439,if_neg b440,if_neg b441,if_neg b442,if_neg b443,if_neg b444,if_neg b445,if_neg b446,if_neg b447,if_pos b448]
  rw [v449]
  have b450 : ((4 % 3) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448; omega
  have b451 : ¬ (4 = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450; omega
  have b452 : ¬ (((h - ((4 - 1) / 3)) + 3) < h) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451; omega
  have b453 : ¬ ((((h - ((4 - 1) / 3)) + 3) - h) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451; omega
  have v454 : lm h 4 = ((3 * (h - (((h - ((4 - 1) / 3)) + 3) - h))) + 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_pos b437,if_neg b439,if_neg b440,if_neg b441,if_neg b442,if_neg b443,if_neg b444,if_neg b445,if_neg b446,if_neg b447,if_pos b448,if_pos b450,if_neg b451,if_neg b452,if_neg b453]
  rw [v454]
  have b455 : (((3 * (h - (((h - ((4 - 1) / 3)) + 3) - h))) + 1) < ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451 b453; omega
  have v456 : rp2 h ((3 * (h - (((h - ((4 - 1) / 3)) + 3) - h))) + 1) = (((3 * (h - (((h - ((4 - 1) / 3)) + 3) - h))) + 1) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_pos b437,if_neg b439,if_neg b440,if_neg b441,if_neg b442,if_neg b443,if_neg b444,if_neg b445,if_neg b446,if_neg b447,if_pos b448,if_pos b450,if_neg b451,if_neg b452,if_neg b453,if_pos b455]
  rw [v456]
  have b457 : ¬ ((((3 * (h - (((h - ((4 - 1) / 3)) + 3) - h))) + 1) + 2) = (3 * h)) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451 b453 b455; omega
  have b458 : ¬ ((((3 * (h - (((h - ((4 - 1) / 3)) + 3) - h))) + 1) + 2) < 2) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451 b452 b453 b455 b457; omega
  have v459 : m2 h (((3 * (h - (((h - ((4 - 1) / 3)) + 3) - h))) + 1) + 2) = ((((3 * (h - (((h - ((4 - 1) / 3)) + 3) - h))) + 1) + 2) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_pos b437,if_neg b439,if_neg b440,if_neg b441,if_neg b442,if_neg b443,if_neg b444,if_neg b445,if_neg b446,if_neg b447,if_pos b448,if_pos b450,if_neg b451,if_neg b452,if_neg b453,if_pos b455,if_neg b457,if_neg b458]
  rw [v459]
  have b460 : ¬ (((((3 * (h - (((h - ((4 - 1) / 3)) + 3) - h))) + 1) + 2) - 2) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451 b452 b453 b455 b457 b458; omega
  have b461 : ¬ (((((3 * (h - (((h - ((4 - 1) / 3)) + 3) - h))) + 1) + 2) - 2) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451 b453 b455 b457 b458 b460; omega
  have b462 : ¬ (((((3 * (h - (((h - ((4 - 1) / 3)) + 3) - h))) + 1) + 2) - 2) = 2) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451 b452 b453 b455 b457 b458 b460 b461; omega
  have b463 : ¬ (((((3 * (h - (((h - ((4 - 1) / 3)) + 3) - h))) + 1) + 2) - 2) < ((3 * h) - 6)) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451 b453 b455 b457 b458 b460 b462; omega
  have b464 : ¬ (((((3 * (h - (((h - ((4 - 1) / 3)) + 3) - h))) + 1) + 2) - 2) = ((3 * h) - 6)) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451 b453 b455 b457 b458 b460 b462 b463; omega
  have b465 : (((((3 * (h - (((h - ((4 - 1) / 3)) + 3) - h))) + 1) + 2) - 2) = ((3 * h) - 5)) := by clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451 b453 b455 b457 b458 b460 b462; omega
  have v466 : e h ((((3 * (h - (((h - ((4 - 1) / 3)) + 3) - h))) + 1) + 2) - 2) = 1 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_pos b437,if_neg b439,if_neg b440,if_neg b441,if_neg b442,if_neg b443,if_neg b444,if_neg b445,if_neg b446,if_neg b447,if_pos b448,if_pos b450,if_neg b451,if_neg b452,if_neg b453,if_pos b455,if_neg b457,if_neg b458,if_neg b460,if_neg b461,if_neg b462,if_neg b463,if_neg b464,if_pos b465]
  rw [v466]
  have b467 : ¬ ((i % 3) = 1) := by clear b1 b29 b63 b103 b359 b403 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451 b452 b453 b455 b457 b458 b460 b461 b462 b463 b464 b465; omega
  have b468 : ¬ (i = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b403 b439 b440 b441 b442 b443 b444 b446 b447 b448 b450 b451 b452 b453 b455 b457 b458 b460 b461 b462 b463 b464 b465 b467; omega
  have b469 : ¬ (i = (3 * h)) := by clear b1 b29 b63 b103 b359 b403 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451 b452 b453 b455 b457 b458 b460 b461 b462 b463 b464 b465 b467 b468; omega
  have b470 : ¬ ((i % 3) = 0) := by clear b1 b29 b63 b103 b359 b403 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451 b452 b453 b455 b457 b458 b460 b461 b462 b463 b464 b465 b467 b468 b469; omega
  have b471 : ¬ ((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b359 b403 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451 b452 b453 b455 b457 b458 b460 b461 b462 b463 b464 b465 b467 b468 b469 b470; omega
  have b472 : (((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) = 0) := by clear b1 b29 b63 b103 b359 b403 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451 b452 b453 b455 b457 b458 b460 b461 b462 b463 b464 b465 b467 b468 b469 b470; omega
  have v473 : xp h i = 1 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_pos b437,if_neg b439,if_neg b440,if_neg b441,if_neg b442,if_neg b443,if_neg b444,if_neg b445,if_neg b446,if_neg b447,if_pos b448,if_pos b450,if_neg b451,if_neg b452,if_neg b453,if_pos b455,if_neg b457,if_neg b458,if_neg b460,if_neg b461,if_neg b462,if_neg b463,if_neg b464,if_pos b465,if_neg b467,if_neg b468,if_neg b469,if_neg b470,if_neg b471,if_pos b472]
  rw [v473]
  all_goals (clear b1 b29 b63 b103 b359 b403 b437 b439 b440 b441 b442 b443 b444 b445 b446 b447 b448 b450 b451 b452 b453 b455 b457 b458 b460 b461 b462 b463 b464 b465 b467 b468 b469 b470 b471 b472; omega)
end FamilyArith538
