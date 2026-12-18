import ArithDefs536
namespace Arith536
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part1 (h i : ℕ) (hh : 3≤h) (hi : i≤6*h) (b1 : (i = 0)) :
    lpos h (posz h (negrot h (negz h (lneg h (e h i))))) = e h (xpow h i) := by
  have v2 : e h i = 7 := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_pos b1]
  rw [v2]
  have b3 : ((7 % 3) = 1) := by omega
  have b4 : ¬ (7 = 1) := by omega
  have b5 : ¬ ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) < (2 * h)) := by omega
  have b6 : ¬ (((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)) = 0) := by omega
  have v7 : lneg h 7 = ((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_pos b1,if_pos b3,if_neg b4,if_neg b5,if_neg b6]
  rw [v7]
  have b8 : ¬ (((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) = (6 * h)) := by omega
  have b9 : ¬ ((((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) < (6 * h)) := by omega
  have v10 : negz h ((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) = ((((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_pos b1,if_pos b3,if_neg b4,if_neg b5,if_neg b6,if_neg b8,if_neg b9]
  rw [v10]
  have b11 : ¬ (((((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) < 2) := by omega
  have v12 : negrot h ((((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) = (((((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_pos b1,if_pos b3,if_neg b4,if_neg b5,if_neg b6,if_neg b8,if_neg b9,if_neg b11]
  rw [v12]
  have b13 : ¬ ((((((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) = (6 * h)) := by omega
  have b14 : (((((((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) < (6 * h)) := by omega
  have v15 : posz h (((((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) = ((((((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_pos b1,if_pos b3,if_neg b4,if_neg b5,if_neg b6,if_neg b8,if_neg b9,if_neg b11,if_neg b13,if_pos b14]
  rw [v15]
  have b16 : ((((((((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) % 3) = 1) := by omega
  have b17 : ¬ (((((((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) = 1) := by omega
  have b18 : ((((2 * h) - ((((((((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) - 1) / 3)) + (h - 2)) < (2 * h)) := by omega
  have b19 : ¬ ((((2 * h) - ((((((((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) - 1) / 3)) + (h - 2)) = 0) := by omega
  have v20 : lpos h ((((((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) = ((3 * ((2 * h) - (((2 * h) - ((((((((3 * ((2 * h) - ((((2 * h) - ((7 - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) - 1) / 3)) + (h - 2)))) + 1) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_pos b1,if_pos b3,if_neg b4,if_neg b5,if_neg b6,if_neg b8,if_neg b9,if_neg b11,if_neg b13,if_pos b14,if_pos b16,if_neg b17,if_pos b18,if_neg b19]
  rw [v20]
  have v21 : xpow h i = i := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_pos b1,if_pos b3,if_neg b4,if_neg b5,if_neg b6,if_neg b8,if_neg b9,if_neg b11,if_neg b13,if_pos b14,if_pos b16,if_neg b17,if_pos b18,if_neg b19]
  rw [v21]
  have v22 : e h i = 7 := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_pos b1,if_pos b3,if_neg b4,if_neg b5,if_neg b6,if_neg b8,if_neg b9,if_neg b11,if_neg b13,if_pos b14,if_pos b16,if_neg b17,if_pos b18,if_neg b19]
  rw [v22]
  all_goals omega
end Arith536
