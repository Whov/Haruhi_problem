import FamilyArithDefs538
namespace FamilyArith538
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part12 (h i : ℕ) (hh : 5≤h) (hi : i≤3*h) (b1 : ¬ (i = 0)) (b29 : ¬ (i = 1)) (b63 : ¬ (i = 2)) (b103 : ¬ (i < ((3 * h) - 6))) (b359 : ¬ (i = ((3 * h) - 6))) (b403 : ¬ (i = ((3 * h) - 5))) (b437 : ¬ (i = ((3 * h) - 4))) (b474 : ¬ (i = ((3 * h) - 3))) (b508 : ¬ (i = ((3 * h) - 2))) (b535 : (i = ((3 * h) - 1))) :
    e h (m2 h (rp2 h (lm h (e h (e h i))))) = xp h i := by
  have v536 : e h i = 4 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_neg b508,if_pos b535]
  rw [v536]
  have b537 : ¬ (4 = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535; omega
  have b538 : ¬ (4 = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537; omega
  have b539 : ¬ (4 = 2) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538; omega
  have b540 : (4 < ((3 * h) - 6)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539; omega
  have b541 : ¬ ((4 % 3) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540; omega
  have b542 : ((4 % 3) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540 b541; omega
  have v543 : e h 4 = (4 + 6) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_neg b508,if_pos b535,if_neg b537,if_neg b538,if_neg b539,if_pos b540,if_neg b541,if_pos b542]
  rw [v543]
  have b544 : (((4 + 6) % 3) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540 b541 b542; omega
  have b545 : ¬ ((4 + 6) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540 b541 b542 b544; omega
  have b546 : ¬ (((h - (((4 + 6) - 1) / 3)) + 3) < h) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540 b541 b542 b544 b545; omega
  have b547 : ((((h - (((4 + 6) - 1) / 3)) + 3) - h) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540 b541 b542 b544 b545; omega
  have v548 : lm h (4 + 6) = 1 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_neg b508,if_pos b535,if_neg b537,if_neg b538,if_neg b539,if_pos b540,if_neg b541,if_pos b542,if_pos b544,if_neg b545,if_neg b546,if_pos b547]
  rw [v548]
  have b549 : (1 < ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540 b541 b542 b544 b545 b546 b547; omega
  have v550 : rp2 h 1 = (1 + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_neg b508,if_pos b535,if_neg b537,if_neg b538,if_neg b539,if_pos b540,if_neg b541,if_pos b542,if_pos b544,if_neg b545,if_neg b546,if_pos b547,if_pos b549]
  rw [v550]
  have b551 : ¬ ((1 + 2) = (3 * h)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540 b541 b542 b544 b545 b546 b547 b549; omega
  have b552 : ¬ ((1 + 2) < 2) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540 b541 b542 b544 b545 b546 b547 b549 b551; omega
  have v553 : m2 h (1 + 2) = ((1 + 2) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_neg b508,if_pos b535,if_neg b537,if_neg b538,if_neg b539,if_pos b540,if_neg b541,if_pos b542,if_pos b544,if_neg b545,if_neg b546,if_pos b547,if_pos b549,if_neg b551,if_neg b552]
  rw [v553]
  have b554 : ¬ (((1 + 2) - 2) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540 b541 b542 b544 b545 b546 b547 b549 b551 b552; omega
  have b555 : (((1 + 2) - 2) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540 b541 b542 b544 b545 b546 b547 b549 b551 b552 b554; omega
  have v556 : e h ((1 + 2) - 2) = 5 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_neg b508,if_pos b535,if_neg b537,if_neg b538,if_neg b539,if_pos b540,if_neg b541,if_pos b542,if_pos b544,if_neg b545,if_neg b546,if_pos b547,if_pos b549,if_neg b551,if_neg b552,if_neg b554,if_pos b555]
  rw [v556]
  have b557 : ¬ ((i % 3) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b537 b538 b539 b540 b541 b542 b544 b545 b546 b547 b549 b551 b552 b554 b555; omega
  have b558 : ((1 + ((2 * h) - 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540 b541 b542 b544 b545 b546 b547 b549 b551 b552 b554 b555 b557; omega
  have b559 : ¬ ((1 + ((2 * h) - 3)) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540 b541 b542 b544 b545 b546 b547 b549 b551 b552 b554 b555 b557 b558; omega
  have b560 : ¬ ((1 + ((2 * h) - 3)) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540 b541 b542 b544 b545 b546 b547 b549 b551 b552 b554 b555 b557 b558 b559; omega
  have b561 : ¬ ((1 + ((2 * h) - 3)) = 2) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540 b541 b542 b544 b545 b546 b547 b549 b551 b552 b554 b555 b557 b558 b559 b560; omega
  have b562 : ¬ (((1 + ((2 * h) - 3)) % 2) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540 b541 b542 b544 b545 b546 b547 b549 b551 b552 b554 b555 b557 b558 b559 b560 b561; omega
  have v563 : xp h i = ((3 * (h - (((1 + ((2 * h) - 3)) - 2) / 2))) - 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_neg b508,if_pos b535,if_neg b537,if_neg b538,if_neg b539,if_pos b540,if_neg b541,if_pos b542,if_pos b544,if_neg b545,if_neg b546,if_pos b547,if_pos b549,if_neg b551,if_neg b552,if_neg b554,if_pos b555,if_neg b557,if_pos b558,if_neg b559,if_neg b560,if_neg b561,if_neg b562]
  rw [v563]
  all_goals (clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b537 b538 b539 b540 b541 b542 b544 b545 b546 b547 b549 b551 b552 b554 b555 b557 b558 b559 b560 b561 b562; omega)
end FamilyArith538
