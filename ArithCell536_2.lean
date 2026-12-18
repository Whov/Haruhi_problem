import ArithDefs536
namespace Arith536
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part2 (h i : ℕ) (hh : 3≤h) (hi : i≤6*h) (b1 : ¬ (i = 0)) (b23 : (i = 1)) :
    lpos h (posz h (negrot h (negz h (lneg h (e h i))))) = e h (xpow h i) := by
  have v24 : e h i = 5 := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_pos b23]
  rw [v24]
  have b25 : ¬ ((5 % 3) = 1) := by omega
  have b26 : ¬ (5 = 0) := by omega
  have b27 : ¬ (5 = (6 * h)) := by omega
  have b28 : ¬ (5 = ((6 * h) - 1)) := by omega
  have b29 : ((5 % 3) = 2) := by omega
  have b30 : ((((2 * h) - ((5 - 2) / 3)) + 2) < ((4 * h) + 1)) := by omega
  have b31 : ¬ ((((2 * h) - ((5 - 2) / 3)) + 2) = 0) := by omega
  have b32 : ¬ ((((2 * h) - ((5 - 2) / 3)) + 2) = 1) := by omega
  have b33 : ¬ ((((2 * h) - ((5 - 2) / 3)) + 2) < ((2 * h) + 1)) := by omega
  have b34 : ((((2 * h) - ((5 - 2) / 3)) + 2) = ((2 * h) + 1)) := by omega
  have v35 : lneg h 5 = ((6 * h) - 1) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_pos b23,if_neg b25,if_neg b26,if_neg b27,if_neg b28,if_pos b29,if_pos b30,if_neg b31,if_neg b32,if_neg b33,if_pos b34]
  rw [v35]
  have b36 : ¬ (((6 * h) - 1) = (6 * h)) := by omega
  have b37 : ¬ ((((6 * h) - 1) + ((3 * h) + 3)) < (6 * h)) := by omega
  have v38 : negz h ((6 * h) - 1) = ((((6 * h) - 1) + ((3 * h) + 3)) - (6 * h)) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_pos b23,if_neg b25,if_neg b26,if_neg b27,if_neg b28,if_pos b29,if_pos b30,if_neg b31,if_neg b32,if_neg b33,if_pos b34,if_neg b36,if_neg b37]
  rw [v38]
  have b39 : ¬ (((((6 * h) - 1) + ((3 * h) + 3)) - (6 * h)) < 2) := by omega
  have v40 : negrot h ((((6 * h) - 1) + ((3 * h) + 3)) - (6 * h)) = (((((6 * h) - 1) + ((3 * h) + 3)) - (6 * h)) - 2) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_pos b23,if_neg b25,if_neg b26,if_neg b27,if_neg b28,if_pos b29,if_pos b30,if_neg b31,if_neg b32,if_neg b33,if_pos b34,if_neg b36,if_neg b37,if_neg b39]
  rw [v40]
  have b41 : ¬ ((((((6 * h) - 1) + ((3 * h) + 3)) - (6 * h)) - 2) = (6 * h)) := by omega
  have b42 : (((((((6 * h) - 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) < (6 * h)) := by omega
  have v43 : posz h (((((6 * h) - 1) + ((3 * h) + 3)) - (6 * h)) - 2) = ((((((6 * h) - 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_pos b23,if_neg b25,if_neg b26,if_neg b27,if_neg b28,if_pos b29,if_pos b30,if_neg b31,if_neg b32,if_neg b33,if_pos b34,if_neg b36,if_neg b37,if_neg b39,if_neg b41,if_pos b42]
  rw [v43]
  have b44 : ¬ ((((((((6 * h) - 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) % 3) = 1) := by omega
  have b45 : ¬ (((((((6 * h) - 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) = 0) := by omega
  have b46 : ¬ (((((((6 * h) - 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) = (6 * h)) := by omega
  have b47 : (((((((6 * h) - 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) = ((6 * h) - 1)) := by omega
  have b48 : ((((2 * h) + 1) + (h - 2)) < ((4 * h) + 1)) := by omega
  have b49 : ¬ ((((2 * h) + 1) + (h - 2)) = 0) := by omega
  have b50 : ¬ ((((2 * h) + 1) + (h - 2)) = 1) := by omega
  have b51 : ¬ ((((2 * h) + 1) + (h - 2)) < ((2 * h) + 1)) := by omega
  have b52 : ¬ ((((2 * h) + 1) + (h - 2)) = ((2 * h) + 1)) := by omega
  have v53 : lpos h ((((((6 * h) - 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) = (3 * (((4 * h) + 1) - (((2 * h) + 1) + (h - 2)))) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_pos b23,if_neg b25,if_neg b26,if_neg b27,if_neg b28,if_pos b29,if_pos b30,if_neg b31,if_neg b32,if_neg b33,if_pos b34,if_neg b36,if_neg b37,if_neg b39,if_neg b41,if_pos b42,if_neg b44,if_neg b45,if_neg b46,if_pos b47,if_pos b48,if_neg b49,if_neg b50,if_neg b51,if_neg b52]
  rw [v53]
  have b54 : ((i % 3) = 1) := by omega
  have b55 : ¬ ((2 * h) = 0) := by omega
  have b56 : ¬ ((2 * h) = 1) := by omega
  have b57 : ¬ ((2 * h) = 2) := by omega
  have b58 : ¬ (((2 * h) % 2) = 1) := by omega
  have v59 : xpow h i = ((3 * ((2 * h) - (((2 * h) - 2) / 2))) - 1) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_pos b23,if_neg b25,if_neg b26,if_neg b27,if_neg b28,if_pos b29,if_pos b30,if_neg b31,if_neg b32,if_neg b33,if_pos b34,if_neg b36,if_neg b37,if_neg b39,if_neg b41,if_pos b42,if_neg b44,if_neg b45,if_neg b46,if_pos b47,if_pos b48,if_neg b49,if_neg b50,if_neg b51,if_neg b52,if_pos b54,if_neg b55,if_neg b56,if_neg b57,if_neg b58]
  rw [v59]
  have b60 : ¬ (((3 * ((2 * h) - (((2 * h) - 2) / 2))) - 1) = 0) := by omega
  have b61 : ¬ (((3 * ((2 * h) - (((2 * h) - 2) / 2))) - 1) = 1) := by omega
  have b62 : ¬ (((3 * ((2 * h) - (((2 * h) - 2) / 2))) - 1) = 2) := by omega
  have b63 : (((3 * ((2 * h) - (((2 * h) - 2) / 2))) - 1) < ((6 * h) - 6)) := by omega
  have b64 : ¬ ((((3 * ((2 * h) - (((2 * h) - 2) / 2))) - 1) % 3) = 0) := by omega
  have b65 : ¬ ((((3 * ((2 * h) - (((2 * h) - 2) / 2))) - 1) % 3) = 1) := by omega
  have v66 : e h ((3 * ((2 * h) - (((2 * h) - 2) / 2))) - 1) = (((3 * ((2 * h) - (((2 * h) - 2) / 2))) - 1) + 4) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_pos b23,if_neg b25,if_neg b26,if_neg b27,if_neg b28,if_pos b29,if_pos b30,if_neg b31,if_neg b32,if_neg b33,if_pos b34,if_neg b36,if_neg b37,if_neg b39,if_neg b41,if_pos b42,if_neg b44,if_neg b45,if_neg b46,if_pos b47,if_pos b48,if_neg b49,if_neg b50,if_neg b51,if_neg b52,if_pos b54,if_neg b55,if_neg b56,if_neg b57,if_neg b58,if_neg b60,if_neg b61,if_neg b62,if_pos b63,if_neg b64,if_neg b65]
  rw [v66]
  all_goals omega
end Arith536
