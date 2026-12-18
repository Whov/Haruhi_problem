import FamilyArithDefs538
namespace FamilyArith538
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part8 (h i : ℕ) (hh : 5≤h) (hi : i≤3*h) (b1 : ¬ (i = 0)) (b29 : ¬ (i = 1)) (b63 : ¬ (i = 2)) (b103 : ¬ (i < ((3 * h) - 6))) (b359 : ¬ (i = ((3 * h) - 6))) (b403 : (i = ((3 * h) - 5))) :
    e h (m2 h (rp2 h (lm h (e h (e h i))))) = xp h i := by
  have v404 : e h i = 1 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_pos b403]
  rw [v404]
  have b405 : ¬ (1 = 0) := by clear b1 b29 b63 b103 b359 b403; omega
  have b406 : (1 = 1) := by clear b1 b29 b63 b103 b359 b403 b405; omega
  have v407 : e h 1 = 5 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_pos b403,if_neg b405,if_pos b406]
  rw [v407]
  have b408 : ¬ ((5 % 3) = 1) := by clear b1 b29 b63 b103 b359 b403 b405 b406; omega
  have b409 : ¬ (5 = 0) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408; omega
  have b410 : ¬ (5 = (3 * h)) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409; omega
  have b411 : ¬ (5 = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410; omega
  have b412 : ((5 % 3) = 2) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410 b411; omega
  have b413 : ¬ (((h - ((5 - 2) / 3)) + (h + 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410 b411 b412; omega
  have b414 : ¬ ((((h - ((5 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)) = 0) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410 b411 b412; omega
  have b415 : ((((h - ((5 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)) = 1) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410 b411 b412; omega
  have v416 : lm h 5 = (3 * h) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_pos b403,if_neg b405,if_pos b406,if_neg b408,if_neg b409,if_neg b410,if_neg b411,if_pos b412,if_neg b413,if_neg b414,if_pos b415]
  rw [v416]
  have b417 : ¬ ((3 * h) < ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415; omega
  have v418 : rp2 h (3 * h) = ((3 * h) - ((3 * h) - 1)) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_pos b403,if_neg b405,if_pos b406,if_neg b408,if_neg b409,if_neg b410,if_neg b411,if_pos b412,if_neg b413,if_neg b414,if_pos b415,if_neg b417]
  rw [v418]
  have b419 : ¬ (((3 * h) - ((3 * h) - 1)) = (3 * h)) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415; omega
  have b420 : (((3 * h) - ((3 * h) - 1)) < 2) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415 b417 b419; omega
  have v421 : m2 h ((3 * h) - ((3 * h) - 1)) = (((3 * h) + ((3 * h) - ((3 * h) - 1))) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_pos b403,if_neg b405,if_pos b406,if_neg b408,if_neg b409,if_neg b410,if_neg b411,if_pos b412,if_neg b413,if_neg b414,if_pos b415,if_neg b417,if_neg b419,if_pos b420]
  rw [v421]
  have b422 : ¬ ((((3 * h) + ((3 * h) - ((3 * h) - 1))) - 2) = 0) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415 b419 b420; omega
  have b423 : ¬ ((((3 * h) + ((3 * h) - ((3 * h) - 1))) - 2) = 1) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415 b419 b420 b422; omega
  have b424 : ¬ ((((3 * h) + ((3 * h) - ((3 * h) - 1))) - 2) = 2) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415 b419 b420 b422 b423; omega
  have b425 : ¬ ((((3 * h) + ((3 * h) - ((3 * h) - 1))) - 2) < ((3 * h) - 6)) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415 b419 b420 b423 b424; omega
  have b426 : ¬ ((((3 * h) + ((3 * h) - ((3 * h) - 1))) - 2) = ((3 * h) - 6)) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415 b419 b420 b423 b424 b425; omega
  have b427 : ¬ ((((3 * h) + ((3 * h) - ((3 * h) - 1))) - 2) = ((3 * h) - 5)) := by clear b1 b29 b63 b103 b359 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415 b419 b420 b423 b424 b425 b426; omega
  have b428 : ¬ ((((3 * h) + ((3 * h) - ((3 * h) - 1))) - 2) = ((3 * h) - 4)) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415 b419 b420 b423 b424 b425 b426 b427; omega
  have b429 : ¬ ((((3 * h) + ((3 * h) - ((3 * h) - 1))) - 2) = ((3 * h) - 3)) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415 b419 b420 b423 b424 b425 b426 b427 b428; omega
  have b430 : ¬ ((((3 * h) + ((3 * h) - ((3 * h) - 1))) - 2) = ((3 * h) - 2)) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415 b419 b420 b423 b424 b425 b426 b427 b428 b429; omega
  have b431 : ((((3 * h) + ((3 * h) - ((3 * h) - 1))) - 2) = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b403 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415 b419 b420 b423 b424 b425 b426 b427 b428 b429 b430; omega
  have v432 : e h (((3 * h) + ((3 * h) - ((3 * h) - 1))) - 2) = 4 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_pos b403,if_neg b405,if_pos b406,if_neg b408,if_neg b409,if_neg b410,if_neg b411,if_pos b412,if_neg b413,if_neg b414,if_pos b415,if_neg b417,if_neg b419,if_pos b420,if_neg b422,if_neg b423,if_neg b424,if_neg b425,if_neg b426,if_neg b427,if_neg b428,if_neg b429,if_neg b430,if_pos b431]
  rw [v432]
  have b433 : ((i % 3) = 1) := by clear b1 b29 b63 b103 b359 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415 b417 b419 b420 b422 b423 b424 b425 b426 b427 b428 b429 b430 b431; omega
  have b434 : (((h - ((i - 1) / 3)) + (h - 3)) < h) := by clear b29 b63 b103 b359 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415 b417 b419 b420 b422 b423 b424 b425 b426 b427 b428 b429 b430 b431 b433; omega
  have b435 : ¬ (((h - ((i - 1) / 3)) + (h - 3)) = 0) := by clear b29 b63 b103 b359 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415 b417 b419 b420 b422 b423 b424 b425 b426 b427 b428 b429 b430 b431 b433 b434; omega
  have v436 : xp h i = ((3 * (h - ((h - ((i - 1) / 3)) + (h - 3)))) + 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_pos b403,if_neg b405,if_pos b406,if_neg b408,if_neg b409,if_neg b410,if_neg b411,if_pos b412,if_neg b413,if_neg b414,if_pos b415,if_neg b417,if_neg b419,if_pos b420,if_neg b422,if_neg b423,if_neg b424,if_neg b425,if_neg b426,if_neg b427,if_neg b428,if_neg b429,if_neg b430,if_pos b431,if_pos b433,if_pos b434,if_neg b435]
  rw [v436]
  all_goals (clear b29 b63 b103 b359 b405 b406 b408 b409 b410 b411 b412 b413 b414 b415 b417 b419 b420 b422 b423 b424 b425 b426 b427 b428 b429 b430 b431 b433 b435; omega)
end FamilyArith538
