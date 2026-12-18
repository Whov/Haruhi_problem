import ArithDefs536
namespace Arith536
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part7 (h i : ℕ) (hh : 3≤h) (hi : i≤6*h) (b1 : ¬ (i = 0)) (b23 : ¬ (i = 1)) (b67 : ¬ (i = 2)) (b125 : ¬ (i < ((6 * h) - 6))) (b438 : (i = ((6 * h) - 6))) :
    lpos h (posz h (negrot h (negz h (lneg h (e h i))))) = e h (xpow h i) := by
  have v439 : e h i = (6 * h) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_neg b125,if_pos b438]
  rw [v439]
  have b440 : ¬ (((6 * h) % 3) = 1) := by clear b1 b23 b67 b125 b438; omega
  have b441 : ¬ ((6 * h) = 0) := by clear b1 b23 b67 b125 b438 b440; omega
  have b442 : ((6 * h) = (6 * h)) := by clear b1 b23 b67 b125 b438 b440 b441; omega
  have b443 : ((1 + 2) < ((4 * h) + 1)) := by clear b1 b23 b67 b125 b438 b440 b441 b442; omega
  have b444 : ¬ ((1 + 2) = 0) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443; omega
  have b445 : ¬ ((1 + 2) = 1) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444; omega
  have b446 : ((1 + 2) < ((2 * h) + 1)) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445; omega
  have v447 : lneg h (6 * h) = ((3 * ((2 * h) - (1 + 2))) + 2) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_neg b125,if_pos b438,if_neg b440,if_neg b441,if_pos b442,if_pos b443,if_neg b444,if_neg b445,if_pos b446]
  rw [v447]
  have b448 : ¬ (((3 * ((2 * h) - (1 + 2))) + 2) = (6 * h)) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446; omega
  have b449 : ¬ ((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) < (6 * h)) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448; omega
  have v450 : negz h ((3 * ((2 * h) - (1 + 2))) + 2) = ((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_neg b125,if_pos b438,if_neg b440,if_neg b441,if_pos b442,if_pos b443,if_neg b444,if_neg b445,if_pos b446,if_neg b448,if_neg b449]
  rw [v450]
  have b451 : ¬ (((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) < 2) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448; omega
  have v452 : negrot h ((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) = (((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) - 2) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_neg b125,if_pos b438,if_neg b440,if_neg b441,if_pos b442,if_pos b443,if_neg b444,if_neg b445,if_pos b446,if_neg b448,if_neg b449,if_neg b451]
  rw [v452]
  have b453 : ¬ ((((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) - 2) = (6 * h)) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b451; omega
  have b454 : (((((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) < (6 * h)) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b451 b453; omega
  have v455 : posz h (((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) - 2) = ((((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_neg b125,if_pos b438,if_neg b440,if_neg b441,if_pos b442,if_pos b443,if_neg b444,if_neg b445,if_pos b446,if_neg b448,if_neg b449,if_neg b451,if_neg b453,if_pos b454]
  rw [v455]
  have b456 : ¬ ((((((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) % 3) = 1) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b451 b453 b454; omega
  have b457 : ¬ (((((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) = 0) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b451 b453 b454 b456; omega
  have b458 : ¬ (((((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) = (6 * h)) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b449 b451 b453 b456 b457; omega
  have b459 : ¬ (((((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) = ((6 * h) - 1)) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b451 b453 b454 b456 b457 b458; omega
  have b460 : ((((((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) % 3) = 2) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b451 b453 b454 b457 b458 b459; omega
  have b461 : ((((2 * h) - ((((((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) - 2) / 3)) + (h - 2)) < ((4 * h) + 1)) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b451 b453 b454 b456 b457 b458 b459 b460; omega
  have b462 : ¬ ((((2 * h) - ((((((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) - 2) / 3)) + (h - 2)) = 0) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b451 b453 b454 b456 b457 b458 b459 b460 b461; omega
  have b463 : ¬ ((((2 * h) - ((((((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) - 2) / 3)) + (h - 2)) = 1) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462; omega
  have b464 : ((((2 * h) - ((((((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) - 2) / 3)) + (h - 2)) < ((2 * h) + 1)) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462 b463; omega
  have v465 : lpos h ((((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) = ((3 * ((2 * h) - (((2 * h) - ((((((((3 * ((2 * h) - (1 + 2))) + 2) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) - 2) / 3)) + (h - 2)))) + 2) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_neg b125,if_pos b438,if_neg b440,if_neg b441,if_pos b442,if_pos b443,if_neg b444,if_neg b445,if_pos b446,if_neg b448,if_neg b449,if_neg b451,if_neg b453,if_pos b454,if_neg b456,if_neg b457,if_neg b458,if_neg b459,if_pos b460,if_pos b461,if_neg b462,if_neg b463,if_pos b464]
  rw [v465]
  have b466 : ¬ ((i % 3) = 1) := by clear b1 b23 b67 b440 b441 b442 b443 b444 b445 b446 b448 b449 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462 b463 b464; omega
  have b467 : ¬ (i = ((6 * h) - 1)) := by clear b1 b23 b67 b125 b440 b441 b442 b443 b444 b445 b446 b448 b449 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462 b463 b464 b466; omega
  have b468 : ¬ (i = (6 * h)) := by clear b1 b23 b67 b125 b440 b441 b442 b443 b444 b445 b446 b448 b449 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462 b463 b464 b466 b467; omega
  have b469 : ((i % 3) = 0) := by clear b1 b23 b67 b440 b441 b442 b443 b444 b445 b446 b448 b449 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462 b463 b464 b467 b468; omega
  have b470 : ((((2 * ((2 * h) - (i / 3))) + 1) + (2 * h)) < ((4 * h) + 1)) := by clear b1 b23 b67 b440 b441 b442 b443 b444 b445 b446 b448 b449 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462 b463 b464 b466 b467 b468; omega
  have b471 : ¬ ((((2 * ((2 * h) - (i / 3))) + 1) + (2 * h)) = 0) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b449 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462 b463 b464 b466 b467 b468 b469 b470; omega
  have b472 : ¬ ((((2 * ((2 * h) - (i / 3))) + 1) + (2 * h)) = 1) := by clear b1 b23 b67 b125 b440 b441 b442 b443 b444 b445 b446 b448 b449 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462 b463 b464 b466 b467 b468 b469 b470 b471; omega
  have b473 : ¬ ((((2 * ((2 * h) - (i / 3))) + 1) + (2 * h)) = 2) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b449 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462 b463 b464 b466 b467 b468 b469 b470 b471 b472; omega
  have b474 : (((((2 * ((2 * h) - (i / 3))) + 1) + (2 * h)) % 2) = 1) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b449 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462 b463 b464 b466 b467 b468 b469 b470 b471 b472 b473; omega
  have v475 : xpow h i = (3 * ((2 * h) - (((((2 * ((2 * h) - (i / 3))) + 1) + (2 * h)) - 1) / 2))) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_neg b125,if_pos b438,if_neg b440,if_neg b441,if_pos b442,if_pos b443,if_neg b444,if_neg b445,if_pos b446,if_neg b448,if_neg b449,if_neg b451,if_neg b453,if_pos b454,if_neg b456,if_neg b457,if_neg b458,if_neg b459,if_pos b460,if_pos b461,if_neg b462,if_neg b463,if_pos b464,if_neg b466,if_neg b467,if_neg b468,if_pos b469,if_pos b470,if_neg b471,if_neg b472,if_neg b473,if_pos b474]
  rw [v475]
  have b476 : ¬ ((3 * ((2 * h) - (((((2 * ((2 * h) - (i / 3))) + 1) + (2 * h)) - 1) / 2))) = 0) := by clear b1 b23 b67 b440 b441 b442 b443 b444 b445 b446 b448 b449 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462 b463 b464 b466 b467 b468 b470 b471 b472 b473 b474; omega
  have b477 : ¬ ((3 * ((2 * h) - (((((2 * ((2 * h) - (i / 3))) + 1) + (2 * h)) - 1) / 2))) = 1) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b449 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462 b463 b464 b466 b467 b468 b469 b470 b471 b472 b473 b474 b476; omega
  have b478 : ¬ ((3 * ((2 * h) - (((((2 * ((2 * h) - (i / 3))) + 1) + (2 * h)) - 1) / 2))) = 2) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b449 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462 b463 b464 b466 b467 b468 b469 b470 b471 b472 b473 b474 b476 b477; omega
  have b479 : ((3 * ((2 * h) - (((((2 * ((2 * h) - (i / 3))) + 1) + (2 * h)) - 1) / 2))) < ((6 * h) - 6)) := by clear b1 b23 b67 b125 b440 b441 b442 b443 b444 b445 b446 b448 b449 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462 b463 b464 b466 b467 b468 b469 b470 b471 b472 b473 b474 b477 b478; omega
  have b480 : (((3 * ((2 * h) - (((((2 * ((2 * h) - (i / 3))) + 1) + (2 * h)) - 1) / 2))) % 3) = 0) := by clear b1 b23 b67 b125 b438 b440 b441 b442 b443 b444 b445 b446 b448 b449 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462 b463 b464 b466 b467 b468 b469 b470 b471 b472 b473 b474 b476 b477 b478 b479; omega
  have v481 : e h (3 * ((2 * h) - (((((2 * ((2 * h) - (i / 3))) + 1) + (2 * h)) - 1) / 2))) = ((3 * ((2 * h) - (((((2 * ((2 * h) - (i / 3))) + 1) + (2 * h)) - 1) / 2))) + 5) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_neg b125,if_pos b438,if_neg b440,if_neg b441,if_pos b442,if_pos b443,if_neg b444,if_neg b445,if_pos b446,if_neg b448,if_neg b449,if_neg b451,if_neg b453,if_pos b454,if_neg b456,if_neg b457,if_neg b458,if_neg b459,if_pos b460,if_pos b461,if_neg b462,if_neg b463,if_pos b464,if_neg b466,if_neg b467,if_neg b468,if_pos b469,if_pos b470,if_neg b471,if_neg b472,if_neg b473,if_pos b474,if_neg b476,if_neg b477,if_neg b478,if_pos b479,if_pos b480]
  rw [v481]
  all_goals (clear b1 b23 b67 b440 b441 b442 b443 b444 b445 b446 b448 b451 b453 b454 b456 b457 b458 b459 b460 b461 b462 b463 b466 b467 b468 b470 b471 b472 b473 b474 b477 b478 b479 b480; omega)
end Arith536
