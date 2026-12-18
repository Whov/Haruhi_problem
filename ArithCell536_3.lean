import ArithDefs536
namespace Arith536
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part3 (h i : ℕ) (hh : 3≤h) (hi : i≤6*h) (b1 : ¬ (i = 0)) (b23 : ¬ (i = 1)) (b67 : (i = 2)) :
    lpos h (posz h (negrot h (negz h (lneg h (e h i))))) = e h (xpow h i) := by
  have v68 : e h i = 6 := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_pos b67]
  rw [v68]
  have b69 : ¬ ((6 % 3) = 1) := by omega
  have b70 : ¬ (6 = 0) := by omega
  have b71 : ¬ (6 = (6 * h)) := by omega
  have b72 : ¬ (6 = ((6 * h) - 1)) := by omega
  have b73 : ¬ ((6 % 3) = 2) := by omega
  have b74 : ¬ (((((4 * h) + 1) - (6 / 3)) + 2) < ((4 * h) + 1)) := by omega
  have b75 : ((((((4 * h) + 1) - (6 / 3)) + 2) - ((4 * h) + 1)) = 0) := by omega
  have v76 : lneg h 6 = 0 := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_pos b67,if_neg b69,if_neg b70,if_neg b71,if_neg b72,if_neg b73,if_neg b74,if_pos b75]
  rw [v76]
  have b77 : ¬ (0 = (6 * h)) := by omega
  have b78 : ((0 + ((3 * h) + 3)) < (6 * h)) := by omega
  have v79 : negz h 0 = (0 + ((3 * h) + 3)) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_pos b67,if_neg b69,if_neg b70,if_neg b71,if_neg b72,if_neg b73,if_neg b74,if_pos b75,if_neg b77,if_pos b78]
  rw [v79]
  have b80 : ¬ ((0 + ((3 * h) + 3)) < 2) := by omega
  have v81 : negrot h (0 + ((3 * h) + 3)) = ((0 + ((3 * h) + 3)) - 2) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_pos b67,if_neg b69,if_neg b70,if_neg b71,if_neg b72,if_neg b73,if_neg b74,if_pos b75,if_neg b77,if_pos b78,if_neg b80]
  rw [v81]
  have b82 : ¬ (((0 + ((3 * h) + 3)) - 2) = (6 * h)) := by omega
  have b83 : ¬ ((((0 + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) < (6 * h)) := by omega
  have v84 : posz h ((0 + ((3 * h) + 3)) - 2) = ((((0 + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_pos b67,if_neg b69,if_neg b70,if_neg b71,if_neg b72,if_neg b73,if_neg b74,if_pos b75,if_neg b77,if_pos b78,if_neg b80,if_neg b82,if_neg b83]
  rw [v84]
  have b85 : ¬ ((((((0 + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) % 3) = 1) := by omega
  have b86 : (((((0 + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) = 0) := by omega
  have b87 : ((0 + (h - 2)) < ((4 * h) + 1)) := by omega
  have b88 : ¬ ((0 + (h - 2)) = 0) := by omega
  by_cases b89 : ((0 + (h - 2)) = 1)
  · skip
    have v90 : lpos h ((((0 + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) = (6 * h) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_pos b67,if_neg b69,if_neg b70,if_neg b71,if_neg b72,if_neg b73,if_neg b74,if_pos b75,if_neg b77,if_pos b78,if_neg b80,if_neg b82,if_neg b83,if_neg b85,if_pos b86,if_pos b87,if_neg b88,if_pos b89]
    rw [v90]
    have b91 : ¬ ((i % 3) = 1) := by omega
    have b92 : ¬ (i = ((6 * h) - 1)) := by omega
    have b93 : ¬ (i = (6 * h)) := by omega
    have b94 : ¬ ((i % 3) = 0) := by omega
    have b95 : ¬ ((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) < ((4 * h) + 1)) := by omega
    have b96 : ¬ (((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) = 0) := by omega
    have b97 : ¬ (((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) = 1) := by omega
    have b98 : ¬ (((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) = 2) := by omega
    have b99 : ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) % 2) = 1) := by omega
    have v100 : xpow h i = (3 * ((2 * h) - ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) - 1) / 2))) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_pos b67,if_neg b69,if_neg b70,if_neg b71,if_neg b72,if_neg b73,if_neg b74,if_pos b75,if_neg b77,if_pos b78,if_neg b80,if_neg b82,if_neg b83,if_neg b85,if_pos b86,if_pos b87,if_neg b88,if_pos b89,if_neg b91,if_neg b92,if_neg b93,if_neg b94,if_neg b95,if_neg b96,if_neg b97,if_neg b98,if_pos b99]
    rw [v100]
    have b101 : ¬ ((3 * ((2 * h) - ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) - 1) / 2))) = 0) := by omega
    have b102 : ¬ ((3 * ((2 * h) - ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) - 1) / 2))) = 1) := by omega
    have b103 : ¬ ((3 * ((2 * h) - ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) - 1) / 2))) = 2) := by omega
    have b104 : ¬ ((3 * ((2 * h) - ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) - 1) / 2))) < ((6 * h) - 6)) := by omega
    have b105 : ((3 * ((2 * h) - ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) - 1) / 2))) = ((6 * h) - 6)) := by omega
    have v106 : e h (3 * ((2 * h) - ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) - 1) / 2))) = (6 * h) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_pos b67,if_neg b69,if_neg b70,if_neg b71,if_neg b72,if_neg b73,if_neg b74,if_pos b75,if_neg b77,if_pos b78,if_neg b80,if_neg b82,if_neg b83,if_neg b85,if_pos b86,if_pos b87,if_neg b88,if_pos b89,if_neg b91,if_neg b92,if_neg b93,if_neg b94,if_neg b95,if_neg b96,if_neg b97,if_neg b98,if_pos b99,if_neg b101,if_neg b102,if_neg b103,if_neg b104,if_pos b105]
    rw [v106]
    all_goals omega
  · skip
    have b107 : ((0 + (h - 2)) < ((2 * h) + 1)) := by omega
    have v108 : lpos h ((((0 + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) = ((3 * ((2 * h) - (0 + (h - 2)))) + 2) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_pos b67,if_neg b69,if_neg b70,if_neg b71,if_neg b72,if_neg b73,if_neg b74,if_pos b75,if_neg b77,if_pos b78,if_neg b80,if_neg b82,if_neg b83,if_neg b85,if_pos b86,if_pos b87,if_neg b88,if_neg b89,if_pos b107]
    rw [v108]
    have b109 : ¬ ((i % 3) = 1) := by omega
    have b110 : ¬ (i = ((6 * h) - 1)) := by omega
    have b111 : ¬ (i = (6 * h)) := by omega
    have b112 : ¬ ((i % 3) = 0) := by omega
    have b113 : ¬ ((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) < ((4 * h) + 1)) := by omega
    have b114 : ¬ (((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) = 0) := by omega
    have b115 : ¬ (((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) = 1) := by omega
    have b116 : ¬ (((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) = 2) := by omega
    have b117 : ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) % 2) = 1) := by omega
    have v118 : xpow h i = (3 * ((2 * h) - ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) - 1) / 2))) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_pos b67,if_neg b69,if_neg b70,if_neg b71,if_neg b72,if_neg b73,if_neg b74,if_pos b75,if_neg b77,if_pos b78,if_neg b80,if_neg b82,if_neg b83,if_neg b85,if_pos b86,if_pos b87,if_neg b88,if_neg b89,if_pos b107,if_neg b109,if_neg b110,if_neg b111,if_neg b112,if_neg b113,if_neg b114,if_neg b115,if_neg b116,if_pos b117]
    rw [v118]
    have b119 : ¬ ((3 * ((2 * h) - ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) - 1) / 2))) = 0) := by omega
    have b120 : ¬ ((3 * ((2 * h) - ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) - 1) / 2))) = 1) := by omega
    have b121 : ¬ ((3 * ((2 * h) - ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) - 1) / 2))) = 2) := by omega
    have b122 : ((3 * ((2 * h) - ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) - 1) / 2))) < ((6 * h) - 6)) := by omega
    have b123 : (((3 * ((2 * h) - ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) - 1) / 2))) % 3) = 0) := by omega
    have v124 : e h (3 * ((2 * h) - ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) - 1) / 2))) = ((3 * ((2 * h) - ((((((2 * ((2 * h) - ((i + 1) / 3))) + 2) + (2 * h)) - ((4 * h) + 1)) - 1) / 2))) + 5) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_pos b67,if_neg b69,if_neg b70,if_neg b71,if_neg b72,if_neg b73,if_neg b74,if_pos b75,if_neg b77,if_pos b78,if_neg b80,if_neg b82,if_neg b83,if_neg b85,if_pos b86,if_pos b87,if_neg b88,if_neg b89,if_pos b107,if_neg b109,if_neg b110,if_neg b111,if_neg b112,if_neg b113,if_neg b114,if_neg b115,if_neg b116,if_pos b117,if_neg b119,if_neg b120,if_neg b121,if_pos b122,if_pos b123]
    rw [v124]
    all_goals omega
end Arith536
