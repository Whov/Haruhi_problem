import FamilyArithDefs538
namespace FamilyArith538
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part10 (h i : ℕ) (hh : 5≤h) (hi : i≤3*h) (b1 : ¬ (i = 0)) (b29 : ¬ (i = 1)) (b63 : ¬ (i = 2)) (b103 : ¬ (i < ((3 * h) - 6))) (b359 : ¬ (i = ((3 * h) - 6))) (b403 : ¬ (i = ((3 * h) - 5))) (b437 : ¬ (i = ((3 * h) - 4))) (b474 : (i = ((3 * h) - 3))) :
    e h (m2 h (rp2 h (lm h (e h (e h i))))) = xp h i := by
  have v475 : e h i = 0 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_pos b474]
  rw [v475]
  have b476 : (0 = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474; omega
  have v477 : e h 0 = 7 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_pos b474,if_pos b476]
  rw [v477]
  have b478 : ((7 % 3) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b476; omega
  have b479 : ¬ (7 = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b476 b478; omega
  have b480 : ¬ (((h - ((7 - 1) / 3)) + 3) < h) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b476 b478 b479; omega
  have b481 : ¬ ((((h - ((7 - 1) / 3)) + 3) - h) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b476 b478 b479; omega
  have v482 : lm h 7 = ((3 * (h - (((h - ((7 - 1) / 3)) + 3) - h))) + 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_pos b474,if_pos b476,if_pos b478,if_neg b479,if_neg b480,if_neg b481]
  rw [v482]
  have b483 : (((3 * (h - (((h - ((7 - 1) / 3)) + 3) - h))) + 1) < ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b476 b478 b479; omega
  have v484 : rp2 h ((3 * (h - (((h - ((7 - 1) / 3)) + 3) - h))) + 1) = (((3 * (h - (((h - ((7 - 1) / 3)) + 3) - h))) + 1) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_pos b474,if_pos b476,if_pos b478,if_neg b479,if_neg b480,if_neg b481,if_pos b483]
  rw [v484]
  have b485 : ((((3 * (h - (((h - ((7 - 1) / 3)) + 3) - h))) + 1) + 2) = (3 * h)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b476 b478 b479 b481; omega
  have v486 : m2 h (((3 * (h - (((h - ((7 - 1) / 3)) + 3) - h))) + 1) + 2) = (3 * h) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_pos b474,if_pos b476,if_pos b478,if_neg b479,if_neg b480,if_neg b481,if_pos b483,if_pos b485]
  rw [v486]
  have b487 : ¬ ((3 * h) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b476 b478 b479 b480 b481 b483 b485; omega
  have b488 : ¬ ((3 * h) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b476 b478 b479 b480 b481 b483 b485 b487; omega
  have b489 : ¬ ((3 * h) = 2) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b476 b478 b479 b480 b481 b483 b485 b487 b488; omega
  have b490 : ¬ ((3 * h) < ((3 * h) - 6)) := by clear b1 b29 b63 b403 b437 b474 b476 b478 b479 b480 b481 b483 b485 b487 b488 b489; omega
  have b491 : ¬ ((3 * h) = ((3 * h) - 6)) := by clear b1 b29 b63 b403 b437 b474 b476 b478 b479 b480 b481 b483 b485 b487 b488 b489 b490; omega
  have b492 : ¬ ((3 * h) = ((3 * h) - 5)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b476 b478 b479 b480 b481 b483 b485 b487 b488 b489 b490 b491; omega
  have b493 : ¬ ((3 * h) = ((3 * h) - 4)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b476 b478 b479 b480 b481 b483 b485 b487 b488 b489 b490 b491 b492; omega
  have b494 : ¬ ((3 * h) = ((3 * h) - 3)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b476 b478 b479 b480 b481 b483 b485 b487 b488 b489 b490 b491 b492 b493; omega
  have b495 : ¬ ((3 * h) = ((3 * h) - 2)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b476 b478 b479 b480 b481 b483 b485 b487 b488 b489 b490 b491 b492 b493 b494; omega
  have b496 : ¬ ((3 * h) = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b476 b478 b479 b480 b481 b483 b485 b487 b488 b489 b490 b491 b492 b493 b494 b495; omega
  have v497 : e h (3 * h) = 2 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_pos b474,if_pos b476,if_pos b478,if_neg b479,if_neg b480,if_neg b481,if_pos b483,if_pos b485,if_neg b487,if_neg b488,if_neg b489,if_neg b490,if_neg b491,if_neg b492,if_neg b493,if_neg b494,if_neg b495,if_neg b496]
  rw [v497]
  have b498 : ¬ ((i % 3) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b476 b478 b479 b480 b481 b483 b485 b487 b488 b489 b490 b491 b492 b493 b494 b495 b496; omega
  have b499 : ¬ (i = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b476 b478 b479 b480 b481 b487 b488 b489 b490 b491 b492 b493 b494 b495 b496 b498; omega
  have b500 : ¬ (i = (3 * h)) := by clear b1 b29 b63 b103 b359 b403 b437 b476 b478 b479 b480 b481 b483 b485 b487 b488 b489 b490 b491 b492 b493 b494 b495 b496 b498 b499; omega
  have b501 : ((i % 3) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b476 b478 b479 b480 b481 b483 b485 b487 b488 b489 b490 b491 b492 b493 b494 b495 b496 b499 b500; omega
  have b502 : ((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b476 b478 b479 b480 b481 b483 b485 b487 b488 b489 b490 b491 b492 b493 b494 b495 b496 b498 b499 b500; omega
  have b503 : ¬ ((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b476 b478 b479 b480 b481 b483 b485 b487 b488 b489 b490 b491 b492 b493 b494 b495 b496 b498 b499 b500 b501 b502; omega
  have b504 : ¬ ((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b476 b478 b479 b480 b481 b483 b485 b487 b488 b489 b490 b491 b492 b493 b494 b495 b496 b498 b499 b500 b501 b502 b503; omega
  have b505 : ¬ ((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) = 2) := by clear b1 b29 b63 b103 b359 b403 b437 b476 b478 b479 b480 b481 b483 b485 b487 b488 b489 b490 b491 b492 b493 b494 b495 b496 b498 b499 b500 b501 b502 b503 b504; omega
  have b506 : ¬ (((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) % 2) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b476 b478 b479 b480 b481 b483 b485 b487 b488 b489 b490 b491 b492 b493 b494 b495 b496 b498 b499 b500 b501 b502 b503 b504 b505; omega
  have v507 : xp h i = ((3 * (h - (((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) - 2) / 2))) - 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_pos b474,if_pos b476,if_pos b478,if_neg b479,if_neg b480,if_neg b481,if_pos b483,if_pos b485,if_neg b487,if_neg b488,if_neg b489,if_neg b490,if_neg b491,if_neg b492,if_neg b493,if_neg b494,if_neg b495,if_neg b496,if_neg b498,if_neg b499,if_neg b500,if_pos b501,if_pos b502,if_neg b503,if_neg b504,if_neg b505,if_neg b506]
  rw [v507]
  all_goals (clear b1 b29 b63 b103 b359 b403 b437 b476 b478 b479 b480 b481 b483 b485 b487 b488 b489 b490 b491 b492 b493 b494 b495 b496 b498 b499 b500 b502 b503 b504 b505 b506; omega)
end FamilyArith538
