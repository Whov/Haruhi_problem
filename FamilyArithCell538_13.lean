import FamilyArithDefs538
namespace FamilyArith538
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part13 (h i : ℕ) (hh : 5≤h) (hi : i≤3*h) (b1 : ¬ (i = 0)) (b29 : ¬ (i = 1)) (b63 : ¬ (i = 2)) (b103 : ¬ (i < ((3 * h) - 6))) (b359 : ¬ (i = ((3 * h) - 6))) (b403 : ¬ (i = ((3 * h) - 5))) (b437 : ¬ (i = ((3 * h) - 4))) (b474 : ¬ (i = ((3 * h) - 3))) (b508 : ¬ (i = ((3 * h) - 2))) (b535 : ¬ (i = ((3 * h) - 1))) :
    e h (m2 h (rp2 h (lm h (e h (e h i))))) = xp h i := by
  have v564 : e h i = 2 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_neg b508,if_neg b535]
  rw [v564]
  have b565 : ¬ (2 = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535; omega
  have b566 : ¬ (2 = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565; omega
  have b567 : (2 = 2) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566; omega
  have v568 : e h 2 = 6 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_neg b508,if_neg b535,if_neg b565,if_neg b566,if_pos b567]
  rw [v568]
  have b569 : ¬ ((6 % 3) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567; omega
  have b570 : ¬ (6 = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569; omega
  have b571 : ¬ (6 = (3 * h)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570; omega
  have b572 : ¬ (6 = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571; omega
  have b573 : ¬ ((6 % 3) = 2) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572; omega
  have b574 : ¬ (((((2 * h) + 1) - (6 / 3)) + (h + 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573; omega
  have b575 : ¬ ((((((2 * h) + 1) - (6 / 3)) + (h + 3)) - ((2 * h) + 1)) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573; omega
  have b576 : ¬ ((((((2 * h) + 1) - (6 / 3)) + (h + 3)) - ((2 * h) + 1)) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575; omega
  have b577 : ¬ ((((((2 * h) + 1) - (6 / 3)) + (h + 3)) - ((2 * h) + 1)) < (h + 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b575 b576; omega
  have b578 : ((((((2 * h) + 1) - (6 / 3)) + (h + 3)) - ((2 * h) + 1)) = (h + 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b575 b576; omega
  have v579 : lm h 6 = ((3 * h) - 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_neg b508,if_neg b535,if_neg b565,if_neg b566,if_pos b567,if_neg b569,if_neg b570,if_neg b571,if_neg b572,if_neg b573,if_neg b574,if_neg b575,if_neg b576,if_neg b577,if_pos b578]
  rw [v579]
  have b580 : ¬ (((3 * h) - 1) < ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578; omega
  have v581 : rp2 h ((3 * h) - 1) = (((3 * h) - 1) - ((3 * h) - 1)) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_neg b508,if_neg b535,if_neg b565,if_neg b566,if_pos b567,if_neg b569,if_neg b570,if_neg b571,if_neg b572,if_neg b573,if_neg b574,if_neg b575,if_neg b576,if_neg b577,if_pos b578,if_neg b580]
  rw [v581]
  have b582 : ¬ ((((3 * h) - 1) - ((3 * h) - 1)) = (3 * h)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580; omega
  have b583 : ((((3 * h) - 1) - ((3 * h) - 1)) < 2) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582; omega
  have v584 : m2 h (((3 * h) - 1) - ((3 * h) - 1)) = (((3 * h) + (((3 * h) - 1) - ((3 * h) - 1))) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_neg b508,if_neg b535,if_neg b565,if_neg b566,if_pos b567,if_neg b569,if_neg b570,if_neg b571,if_neg b572,if_neg b573,if_neg b574,if_neg b575,if_neg b576,if_neg b577,if_pos b578,if_neg b580,if_neg b582,if_pos b583]
  rw [v584]
  have b585 : ¬ ((((3 * h) + (((3 * h) - 1) - ((3 * h) - 1))) - 2) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583; omega
  have b586 : ¬ ((((3 * h) + (((3 * h) - 1) - ((3 * h) - 1))) - 2) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583 b585; omega
  have b587 : ¬ ((((3 * h) + (((3 * h) - 1) - ((3 * h) - 1))) - 2) = 2) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583 b585 b586; omega
  have b588 : ¬ ((((3 * h) + (((3 * h) - 1) - ((3 * h) - 1))) - 2) < ((3 * h) - 6)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583 b585 b586 b587; omega
  have b589 : ¬ ((((3 * h) + (((3 * h) - 1) - ((3 * h) - 1))) - 2) = ((3 * h) - 6)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583 b585 b586 b587 b588; omega
  have b590 : ¬ ((((3 * h) + (((3 * h) - 1) - ((3 * h) - 1))) - 2) = ((3 * h) - 5)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583 b585 b586 b587 b588 b589; omega
  have b591 : ¬ ((((3 * h) + (((3 * h) - 1) - ((3 * h) - 1))) - 2) = ((3 * h) - 4)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583 b585 b586 b587 b588 b589 b590; omega
  have b592 : ¬ ((((3 * h) + (((3 * h) - 1) - ((3 * h) - 1))) - 2) = ((3 * h) - 3)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583 b585 b586 b587 b588 b589 b590 b591; omega
  have b593 : ((((3 * h) + (((3 * h) - 1) - ((3 * h) - 1))) - 2) = ((3 * h) - 2)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583 b585 b586 b587 b588 b589 b590 b591 b592; omega
  have v594 : e h (((3 * h) + (((3 * h) - 1) - ((3 * h) - 1))) - 2) = 3 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_neg b508,if_neg b535,if_neg b565,if_neg b566,if_pos b567,if_neg b569,if_neg b570,if_neg b571,if_neg b572,if_neg b573,if_neg b574,if_neg b575,if_neg b576,if_neg b577,if_pos b578,if_neg b580,if_neg b582,if_pos b583,if_neg b585,if_neg b586,if_neg b587,if_neg b588,if_neg b589,if_neg b590,if_neg b591,if_neg b592,if_pos b593]
  rw [v594]
  have b595 : ¬ ((i % 3) = 1) := by clear b1 b29 b63 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583 b585 b586 b587 b588 b589 b590 b591 b592 b593; omega
  have b596 : (i = (3 * h)) := by clear b1 b29 b63 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583 b585 b586 b587 b588 b589 b590 b591 b592 b593 b595; omega
  have b597 : ((2 + ((2 * h) - 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583 b585 b586 b587 b588 b589 b590 b591 b592 b593 b595 b596; omega
  have b598 : ¬ ((2 + ((2 * h) - 3)) = 0) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583 b585 b586 b587 b588 b589 b590 b591 b592 b593 b595 b596 b597; omega
  have b599 : ¬ ((2 + ((2 * h) - 3)) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583 b585 b586 b587 b588 b589 b590 b591 b592 b593 b595 b596 b597 b598; omega
  have b600 : ¬ ((2 + ((2 * h) - 3)) = 2) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583 b585 b586 b587 b588 b589 b590 b591 b592 b593 b595 b596 b597 b598 b599; omega
  have b601 : (((2 + ((2 * h) - 3)) % 2) = 1) := by clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583 b585 b586 b587 b588 b589 b590 b591 b592 b593 b595 b596 b597 b598 b599 b600; omega
  have v602 : xp h i = (3 * (h - (((2 + ((2 * h) - 3)) - 1) / 2))) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_neg b359,if_neg b403,if_neg b437,if_neg b474,if_neg b508,if_neg b535,if_neg b565,if_neg b566,if_pos b567,if_neg b569,if_neg b570,if_neg b571,if_neg b572,if_neg b573,if_neg b574,if_neg b575,if_neg b576,if_neg b577,if_pos b578,if_neg b580,if_neg b582,if_pos b583,if_neg b585,if_neg b586,if_neg b587,if_neg b588,if_neg b589,if_neg b590,if_neg b591,if_neg b592,if_pos b593,if_neg b595,if_pos b596,if_pos b597,if_neg b598,if_neg b599,if_neg b600,if_pos b601]
  rw [v602]
  all_goals (clear b1 b29 b63 b103 b359 b403 b437 b474 b508 b535 b565 b566 b567 b569 b570 b571 b572 b573 b574 b575 b576 b577 b578 b580 b582 b583 b585 b586 b587 b588 b589 b590 b591 b592 b593 b595 b596 b597 b598 b599 b600 b601; omega)
end FamilyArith538
