import ArithDefs536
namespace Arith536
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part8 (h i : ℕ) (hh : 3≤h) (hi : i≤6*h) (b1 : ¬ (i = 0)) (b23 : ¬ (i = 1)) (b67 : ¬ (i = 2)) (b125 : ¬ (i < ((6 * h) - 6))) (b438 : ¬ (i = ((6 * h) - 6))) (b482 : (i = ((6 * h) - 5))) :
    lpos h (posz h (negrot h (negz h (lneg h (e h i))))) = e h (xpow h i) := by
  have v483 : e h i = 1 := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_neg b125,if_neg b438,if_pos b482]
  rw [v483]
  have b484 : ((1 % 3) = 1) := by clear b1 b23 b67 b125 b438 b482; omega
  have b485 : (1 = 1) := by clear b1 b23 b67 b125 b438 b482 b484; omega
  have b486 : ((0 + (h + 2)) < (2 * h)) := by clear b1 b23 b67 b125 b438 b482 b484 b485; omega
  have b487 : ¬ ((0 + (h + 2)) = 0) := by clear b1 b23 b67 b125 b438 b482 b484 b485 b486; omega
  have v488 : lneg h 1 = ((3 * ((2 * h) - (0 + (h + 2)))) + 1) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_neg b125,if_neg b438,if_pos b482,if_pos b484,if_pos b485,if_pos b486,if_neg b487]
  rw [v488]
  have b489 : ¬ (((3 * ((2 * h) - (0 + (h + 2)))) + 1) = (6 * h)) := by clear b1 b23 b67 b125 b438 b482 b484 b485 b486 b487; omega
  have b490 : ((((3 * ((2 * h) - (0 + (h + 2)))) + 1) + ((3 * h) + 3)) < (6 * h)) := by clear b1 b23 b67 b125 b438 b482 b484 b485 b486 b487 b489; omega
  have v491 : negz h ((3 * ((2 * h) - (0 + (h + 2)))) + 1) = (((3 * ((2 * h) - (0 + (h + 2)))) + 1) + ((3 * h) + 3)) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_neg b125,if_neg b438,if_pos b482,if_pos b484,if_pos b485,if_pos b486,if_neg b487,if_neg b489,if_pos b490]
  rw [v491]
  have b492 : ¬ ((((3 * ((2 * h) - (0 + (h + 2)))) + 1) + ((3 * h) + 3)) < 2) := by clear b1 b23 b67 b125 b438 b482 b484 b485 b486 b487 b489 b490; omega
  have v493 : negrot h (((3 * ((2 * h) - (0 + (h + 2)))) + 1) + ((3 * h) + 3)) = ((((3 * ((2 * h) - (0 + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_neg b125,if_neg b438,if_pos b482,if_pos b484,if_pos b485,if_pos b486,if_neg b487,if_neg b489,if_pos b490,if_neg b492]
  rw [v493]
  have b494 : ¬ (((((3 * ((2 * h) - (0 + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) = (6 * h)) := by clear b1 b23 b67 b125 b438 b482 b484 b485 b486 b487 b489 b490; omega
  have b495 : ¬ ((((((3 * ((2 * h) - (0 + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) < (6 * h)) := by clear b1 b23 b67 b125 b438 b482 b484 b485 b486 b487 b489 b490 b494; omega
  have v496 : posz h ((((3 * ((2 * h) - (0 + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) = ((((((3 * ((2 * h) - (0 + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_neg b125,if_neg b438,if_pos b482,if_pos b484,if_pos b485,if_pos b486,if_neg b487,if_neg b489,if_pos b490,if_neg b492,if_neg b494,if_neg b495]
  rw [v496]
  have b497 : ((((((((3 * ((2 * h) - (0 + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) % 3) = 1) := by clear b1 b23 b67 b125 b438 b482 b484 b485 b486 b487 b489 b490 b494; omega
  have b498 : ¬ (((((((3 * ((2 * h) - (0 + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) = 1) := by clear b1 b23 b67 b125 b438 b482 b484 b485 b486 b487 b489 b490 b494 b495 b497; omega
  have b499 : ¬ ((((2 * h) - ((((((((3 * ((2 * h) - (0 + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) - 1) / 3)) + (h - 2)) < (2 * h)) := by clear b1 b23 b67 b125 b438 b482 b484 b485 b486 b487 b489 b490 b494 b497 b498; omega
  have b500 : (((((2 * h) - ((((((((3 * ((2 * h) - (0 + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) - 1) / 3)) + (h - 2)) - (2 * h)) = 0) := by clear b1 b23 b67 b125 b438 b482 b484 b485 b486 b487 b489 b490 b494 b497 b498; omega
  have v501 : lpos h ((((((3 * ((2 * h) - (0 + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) = 1 := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_neg b125,if_neg b438,if_pos b482,if_pos b484,if_pos b485,if_pos b486,if_neg b487,if_neg b489,if_pos b490,if_neg b492,if_neg b494,if_neg b495,if_pos b497,if_neg b498,if_neg b499,if_pos b500]
  rw [v501]
  have b502 : ((i % 3) = 1) := by clear b1 b23 b67 b125 b438 b484 b485 b486 b487 b489 b490 b492 b494 b495 b497 b498 b499 b500; omega
  have v503 : xpow h i = i := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_neg b125,if_neg b438,if_pos b482,if_pos b484,if_pos b485,if_pos b486,if_neg b487,if_neg b489,if_pos b490,if_neg b492,if_neg b494,if_neg b495,if_pos b497,if_neg b498,if_neg b499,if_pos b500,if_pos b502]
  rw [v503]
  have v504 : e h i = 1 := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_neg b125,if_neg b438,if_pos b482,if_pos b484,if_pos b485,if_pos b486,if_neg b487,if_neg b489,if_pos b490,if_neg b492,if_neg b494,if_neg b495,if_pos b497,if_neg b498,if_neg b499,if_pos b500,if_pos b502]
  rw [v504]
  all_goals (clear b1 b23 b67 b125 b438 b482 b484 b485 b486 b487 b489 b490 b492 b494 b495 b497 b498 b499 b500 b502; omega)
end Arith536
