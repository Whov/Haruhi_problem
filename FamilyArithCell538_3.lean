import FamilyArithDefs538
namespace FamilyArith538
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part3 (h i : ℕ) (hh : 5≤h) (hi : i≤3*h) (b1 : ¬ (i = 0)) (b29 : ¬ (i = 1)) (b63 : (i = 2)) :
    e h (m2 h (rp2 h (lm h (e h (e h i))))) = xp h i := by
  have v64 : e h i = 6 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_pos b63]
  rw [v64]
  have b65 : ¬ (6 = 0) := by clear b1 b29 b63; omega
  have b66 : ¬ (6 = 1) := by clear b1 b29 b63 b65; omega
  have b67 : ¬ (6 = 2) := by clear b1 b29 b63 b65 b66; omega
  have b68 : (6 < ((3 * h) - 6)) := by clear b1 b29 b63 b65 b66 b67; omega
  have b69 : ((6 % 3) = 0) := by clear b1 b29 b63 b65 b66 b67 b68; omega
  have v70 : e h 6 = (6 + 5) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_pos b63,if_neg b65,if_neg b66,if_neg b67,if_pos b68,if_pos b69]
  rw [v70]
  have b71 : ¬ (((6 + 5) % 3) = 1) := by clear b1 b29 b63 b65 b66 b67 b68 b69; omega
  have b72 : ¬ ((6 + 5) = 0) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71; omega
  have b73 : ¬ ((6 + 5) = (3 * h)) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71 b72; omega
  have b74 : ¬ ((6 + 5) = ((3 * h) - 1)) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71 b72 b73; omega
  have b75 : (((6 + 5) % 3) = 2) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71 b72 b73 b74; omega
  have b76 : (((h - (((6 + 5) - 2) / 3)) + (h + 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75; omega
  have b77 : ¬ (((h - (((6 + 5) - 2) / 3)) + (h + 3)) = 0) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76; omega
  have b78 : ¬ (((h - (((6 + 5) - 2) / 3)) + (h + 3)) = 1) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77; omega
  have b79 : ¬ (((h - (((6 + 5) - 2) / 3)) + (h + 3)) < (h + 1)) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78; omega
  have b80 : ¬ (((h - (((6 + 5) - 2) / 3)) + (h + 3)) = (h + 1)) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79; omega
  have v81 : lm h (6 + 5) = (3 * (((2 * h) + 1) - ((h - (((6 + 5) - 2) / 3)) + (h + 3)))) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_pos b63,if_neg b65,if_neg b66,if_neg b67,if_pos b68,if_pos b69,if_neg b71,if_neg b72,if_neg b73,if_neg b74,if_pos b75,if_pos b76,if_neg b77,if_neg b78,if_neg b79,if_neg b80]
  rw [v81]
  have b82 : ((3 * (((2 * h) + 1) - ((h - (((6 + 5) - 2) / 3)) + (h + 3)))) < ((3 * h) - 1)) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b77 b78 b79 b80; omega
  have v83 : rp2 h (3 * (((2 * h) + 1) - ((h - (((6 + 5) - 2) / 3)) + (h + 3)))) = ((3 * (((2 * h) + 1) - ((h - (((6 + 5) - 2) / 3)) + (h + 3)))) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_pos b63,if_neg b65,if_neg b66,if_neg b67,if_pos b68,if_pos b69,if_neg b71,if_neg b72,if_neg b73,if_neg b74,if_pos b75,if_pos b76,if_neg b77,if_neg b78,if_neg b79,if_neg b80,if_pos b82]
  rw [v83]
  have b84 : ¬ (((3 * (((2 * h) + 1) - ((h - (((6 + 5) - 2) / 3)) + (h + 3)))) + 2) = (3 * h)) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b82; omega
  have b85 : ¬ (((3 * (((2 * h) + 1) - ((h - (((6 + 5) - 2) / 3)) + (h + 3)))) + 2) < 2) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b82 b84; omega
  have v86 : m2 h ((3 * (((2 * h) + 1) - ((h - (((6 + 5) - 2) / 3)) + (h + 3)))) + 2) = (((3 * (((2 * h) + 1) - ((h - (((6 + 5) - 2) / 3)) + (h + 3)))) + 2) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_pos b63,if_neg b65,if_neg b66,if_neg b67,if_pos b68,if_pos b69,if_neg b71,if_neg b72,if_neg b73,if_neg b74,if_pos b75,if_pos b76,if_neg b77,if_neg b78,if_neg b79,if_neg b80,if_pos b82,if_neg b84,if_neg b85]
  rw [v86]
  have b87 : ¬ ((((3 * (((2 * h) + 1) - ((h - (((6 + 5) - 2) / 3)) + (h + 3)))) + 2) - 2) = 0) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b77 b78 b79 b80 b82 b84 b85; omega
  have b88 : ¬ ((((3 * (((2 * h) + 1) - ((h - (((6 + 5) - 2) / 3)) + (h + 3)))) + 2) - 2) = 1) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b82 b84 b85 b87; omega
  have b89 : ¬ ((((3 * (((2 * h) + 1) - ((h - (((6 + 5) - 2) / 3)) + (h + 3)))) + 2) - 2) = 2) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b82 b84 b85 b87 b88; omega
  have b90 : ((((3 * (((2 * h) + 1) - ((h - (((6 + 5) - 2) / 3)) + (h + 3)))) + 2) - 2) < ((3 * h) - 6)) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b82 b84 b85 b88 b89; omega
  have b91 : (((((3 * (((2 * h) + 1) - ((h - (((6 + 5) - 2) / 3)) + (h + 3)))) + 2) - 2) % 3) = 0) := by clear b1 b29 b63 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b82 b84 b85 b87 b88 b89 b90; omega
  have v92 : e h (((3 * (((2 * h) + 1) - ((h - (((6 + 5) - 2) / 3)) + (h + 3)))) + 2) - 2) = ((((3 * (((2 * h) + 1) - ((h - (((6 + 5) - 2) / 3)) + (h + 3)))) + 2) - 2) + 5) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_pos b63,if_neg b65,if_neg b66,if_neg b67,if_pos b68,if_pos b69,if_neg b71,if_neg b72,if_neg b73,if_neg b74,if_pos b75,if_pos b76,if_neg b77,if_neg b78,if_neg b79,if_neg b80,if_pos b82,if_neg b84,if_neg b85,if_neg b87,if_neg b88,if_neg b89,if_pos b90,if_pos b91]
  rw [v92]
  have b93 : ¬ ((i % 3) = 1) := by clear b1 b29 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b82 b84 b85 b87 b88 b89 b90 b91; omega
  have b94 : ¬ (i = ((3 * h) - 1)) := by clear b1 b29 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b82 b84 b85 b87 b88 b89 b90 b91 b93; omega
  have b95 : ¬ (i = (3 * h)) := by clear b1 b29 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b82 b84 b85 b87 b88 b89 b90 b91 b93 b94; omega
  have b96 : ¬ ((i % 3) = 0) := by clear b1 b29 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b82 b84 b85 b87 b88 b89 b90 b91 b93 b94 b95; omega
  have b97 : ¬ ((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) < ((2 * h) + 1)) := by clear b1 b29 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b82 b84 b85 b87 b88 b89 b90 b91 b93 b94 b95 b96; omega
  have b98 : ¬ (((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) = 0) := by clear b1 b29 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b82 b84 b85 b87 b88 b89 b90 b91 b93 b94 b95 b96; omega
  have b99 : ¬ (((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) = 1) := by clear b1 b29 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b82 b84 b85 b87 b88 b89 b90 b91 b93 b94 b95 b96 b97 b98; omega
  have b100 : ¬ (((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) = 2) := by clear b1 b29 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b82 b84 b85 b87 b88 b89 b90 b91 b93 b94 b95 b96 b97 b98 b99; omega
  have b101 : ¬ ((((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) % 2) = 1) := by clear b1 b29 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b82 b84 b85 b87 b88 b89 b90 b91 b93 b94 b95 b96 b98 b99 b100; omega
  have v102 : xp h i = ((3 * (h - ((((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) - 2) / 2))) - 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_pos b63,if_neg b65,if_neg b66,if_neg b67,if_pos b68,if_pos b69,if_neg b71,if_neg b72,if_neg b73,if_neg b74,if_pos b75,if_pos b76,if_neg b77,if_neg b78,if_neg b79,if_neg b80,if_pos b82,if_neg b84,if_neg b85,if_neg b87,if_neg b88,if_neg b89,if_pos b90,if_pos b91,if_neg b93,if_neg b94,if_neg b95,if_neg b96,if_neg b97,if_neg b98,if_neg b99,if_neg b100,if_neg b101]
  rw [v102]
  all_goals (clear b1 b29 b65 b66 b67 b68 b69 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b82 b84 b85 b88 b89 b90 b91 b93 b94 b95 b96 b100 b101; omega)
end FamilyArith538
