import FamilyArithDefs538
namespace FamilyArith538
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part4 (h i : ℕ) (hh : 5≤h) (hi : i≤3*h) (b1 : ¬ (i = 0)) (b29 : ¬ (i = 1)) (b63 : ¬ (i = 2)) (b103 : (i < ((3 * h) - 6))) (b104 : ((i % 3) = 0)) :
    e h (m2 h (rp2 h (lm h (e h (e h i))))) = xp h i := by
  have v105 : e h i = (i + 5) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_pos b104]
  rw [v105]
  have b106 : ¬ ((i + 5) = 0) := by clear b1 b29 b63 b103 b104; omega
  have b107 : ¬ ((i + 5) = 1) := by clear b1 b29 b63 b103 b104 b106; omega
  have b108 : ¬ ((i + 5) = 2) := by clear b1 b29 b63 b103 b104 b106 b107; omega
  by_cases b109 : ((i + 5) < ((3 * h) - 6))
  · skip
    have b110 : ¬ (((i + 5) % 3) = 0) := by clear b1 b29 b63 b103 b106 b107 b108 b109; omega
    have b111 : ¬ (((i + 5) % 3) = 1) := by clear b1 b29 b63 b103 b106 b107 b108 b109; omega
    have v112 : e h (i + 5) = ((i + 5) + 4) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_pos b104,if_neg b106,if_neg b107,if_neg b108,if_pos b109,if_neg b110,if_neg b111]
    rw [v112]
    have b113 : ¬ ((((i + 5) + 4) % 3) = 1) := by clear b1 b29 b63 b103 b106 b107 b108 b109 b110 b111; omega
    have b114 : ¬ (((i + 5) + 4) = 0) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b110 b111 b113; omega
    have b115 : ¬ (((i + 5) + 4) = (3 * h)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b110 b111 b113 b114; omega
    have b116 : ¬ (((i + 5) + 4) = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b110 b111 b113 b114 b115; omega
    have b117 : ¬ ((((i + 5) + 4) % 3) = 2) := by clear b1 b29 b63 b103 b106 b107 b108 b109 b110 b111 b113 b114 b115 b116; omega
    have b118 : ¬ (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b110 b111 b113 b114 b115 b116 b117; omega
    have b119 : ¬ ((((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)) = 0) := by clear b103 b104 b106 b107 b108 b110 b111 b113 b114 b115 b116 b117; omega
    have b120 : ¬ ((((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)) = 1) := by clear b103 b104 b106 b107 b108 b110 b111 b113 b114 b115 b116 b117 b118 b119; omega
    have b121 : ((((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)) < (h + 1)) := by clear b103 b106 b107 b108 b109 b110 b111 b113 b114 b115 b116 b117 b119 b120; omega
    have v122 : lm h ((i + 5) + 4) = ((3 * (h - (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_pos b104,if_neg b106,if_neg b107,if_neg b108,if_pos b109,if_neg b110,if_neg b111,if_neg b113,if_neg b114,if_neg b115,if_neg b116,if_neg b117,if_neg b118,if_neg b119,if_neg b120,if_pos b121]
    rw [v122]
    have b123 : (((3 * (h - (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) < ((3 * h) - 1)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b110 b111 b113 b114 b115 b116 b117; omega
    have v124 : rp2 h ((3 * (h - (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) = (((3 * (h - (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_pos b104,if_neg b106,if_neg b107,if_neg b108,if_pos b109,if_neg b110,if_neg b111,if_neg b113,if_neg b114,if_neg b115,if_neg b116,if_neg b117,if_neg b118,if_neg b119,if_neg b120,if_pos b121,if_pos b123]
    rw [v124]
    have b125 : ¬ ((((3 * (h - (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) = (3 * h)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b110 b111 b113 b114 b115 b116 b117 b118 b119 b120 b121 b123; omega
    have b126 : ¬ ((((3 * (h - (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) < 2) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b110 b111 b113 b114 b115 b116 b117 b118 b119 b120 b121 b123 b125; omega
    have v127 : m2 h (((3 * (h - (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) = ((((3 * (h - (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_pos b104,if_neg b106,if_neg b107,if_neg b108,if_pos b109,if_neg b110,if_neg b111,if_neg b113,if_neg b114,if_neg b115,if_neg b116,if_neg b117,if_neg b118,if_neg b119,if_neg b120,if_pos b121,if_pos b123,if_neg b125,if_neg b126]
    rw [v127]
    have b128 : ¬ (((((3 * (h - (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = 0) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b110 b111 b113 b114 b115 b116 b117 b118 b119 b120 b121 b123 b125 b126; omega
    have b129 : ¬ (((((3 * (h - (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = 1) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b110 b111 b113 b114 b115 b116 b117 b118 b119 b120 b121 b123 b125 b126 b128; omega
    have b130 : ¬ (((((3 * (h - (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = 2) := by clear b103 b106 b107 b108 b109 b110 b111 b113 b114 b115 b116 b117 b119 b120 b123 b125 b126 b128 b129; omega
    have b131 : (((((3 * (h - (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) < ((3 * h) - 6)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b110 b111 b113 b114 b115 b116 b117 b119 b120 b121 b123 b125 b126 b128 b129; omega
    have b132 : ¬ ((((((3 * (h - (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) % 3) = 0) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b110 b111 b113 b114 b115 b116 b117 b118 b119 b120 b121 b123 b125 b126 b128 b129 b130 b131; omega
    have b133 : ¬ ((((((3 * (h - (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) % 3) = 1) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b110 b111 b113 b114 b115 b116 b117 b118 b119 b120 b121 b123 b125 b126 b128 b129 b130 b131 b132; omega
    have v134 : e h ((((3 * (h - (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = (((((3 * (h - (((((2 * h) + 1) - (((i + 5) + 4) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) + 4) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_pos b104,if_neg b106,if_neg b107,if_neg b108,if_pos b109,if_neg b110,if_neg b111,if_neg b113,if_neg b114,if_neg b115,if_neg b116,if_neg b117,if_neg b118,if_neg b119,if_neg b120,if_pos b121,if_pos b123,if_neg b125,if_neg b126,if_neg b128,if_neg b129,if_neg b130,if_pos b131,if_neg b132,if_neg b133]
    rw [v134]
    have b135 : ¬ ((i % 3) = 1) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b110 b111 b114 b115 b116 b117 b118 b119 b120 b121 b123 b125 b126 b128 b129 b130 b131 b132 b133; omega
    have b136 : ¬ (i = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b110 b111 b113 b114 b115 b116 b117 b118 b119 b120 b121 b123 b125 b126 b128 b129 b130 b131 b132 b133 b135; omega
    have b137 : ¬ (i = (3 * h)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b110 b111 b113 b114 b115 b116 b117 b118 b119 b120 b121 b123 b125 b126 b128 b129 b130 b131 b132 b133 b135 b136; omega
    have b138 : ¬ ((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b110 b111 b113 b114 b115 b116 b117 b118 b119 b120 b121 b123 b125 b126 b128 b129 b130 b131 b132 b133 b135 b136 b137; omega
    have b139 : ¬ (((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) - ((2 * h) + 1)) = 0) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b110 b111 b113 b114 b115 b116 b117 b118 b119 b120 b121 b123 b125 b126 b128 b129 b130 b131 b132 b133 b135 b136 b137; omega
    have b140 : ¬ (((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) - ((2 * h) + 1)) = 1) := by clear b1 b29 b63 b103 b106 b107 b108 b110 b111 b113 b114 b115 b116 b118 b119 b120 b121 b123 b125 b126 b128 b129 b130 b131 b132 b133 b135 b136 b137 b138 b139; omega
    have b141 : ¬ (((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) - ((2 * h) + 1)) = 2) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b110 b111 b113 b114 b115 b116 b117 b118 b119 b120 b121 b123 b125 b126 b128 b129 b130 b131 b132 b133 b135 b136 b137 b138 b139 b140; omega
    have b142 : ((((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) - ((2 * h) + 1)) % 2) = 1) := by clear b1 b29 b63 b103 b106 b107 b108 b110 b111 b113 b114 b115 b116 b117 b118 b119 b120 b121 b123 b125 b126 b128 b129 b130 b131 b132 b133 b135 b136 b137 b139 b140 b141; omega
    have v143 : xp h i = (3 * (h - ((((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) - ((2 * h) + 1)) - 1) / 2))) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_pos b104,if_neg b106,if_neg b107,if_neg b108,if_pos b109,if_neg b110,if_neg b111,if_neg b113,if_neg b114,if_neg b115,if_neg b116,if_neg b117,if_neg b118,if_neg b119,if_neg b120,if_pos b121,if_pos b123,if_neg b125,if_neg b126,if_neg b128,if_neg b129,if_neg b130,if_pos b131,if_neg b132,if_neg b133,if_neg b135,if_neg b136,if_neg b137,if_neg b138,if_neg b139,if_neg b140,if_neg b141,if_pos b142]
    rw [v143]
    all_goals (clear b103 b106 b107 b108 b110 b111 b113 b114 b115 b116 b117 b119 b120 b121 b123 b125 b126 b128 b129 b131 b132 b133 b135 b136 b137 b140 b141 b142; omega)
  · skip
    have b144 : ¬ ((i + 5) = ((3 * h) - 6)) := by clear b1 b29 b63 b103 b106 b107 b108; omega
    have b145 : ¬ ((i + 5) = ((3 * h) - 5)) := by clear b1 b29 b63 b103 b106 b107 b108 b109 b144; omega
    have b146 : ((i + 5) = ((3 * h) - 4)) := by clear b1 b29 b63 b106 b107 b108; omega
    have v147 : e h (i + 5) = ((3 * h) - 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_pos b104,if_neg b106,if_neg b107,if_neg b108,if_neg b109,if_neg b144,if_neg b145,if_pos b146]
    rw [v147]
    have b148 : ¬ ((((3 * h) - 1) % 3) = 1) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146; omega
    have b149 : ¬ (((3 * h) - 1) = 0) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146 b148; omega
    have b150 : ¬ (((3 * h) - 1) = (3 * h)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149; omega
    have b151 : (((3 * h) - 1) = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150; omega
    have b152 : ¬ (((h + 1) + (h + 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150 b151; omega
    have b153 : ¬ ((((h + 1) + (h + 3)) - ((2 * h) + 1)) = 0) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150 b151 b152; omega
    have b154 : ¬ ((((h + 1) + (h + 3)) - ((2 * h) + 1)) = 1) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150 b151 b152 b153; omega
    have b155 : ((((h + 1) + (h + 3)) - ((2 * h) + 1)) < (h + 1)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150 b151 b152 b153 b154; omega
    have v156 : lm h ((3 * h) - 1) = ((3 * (h - (((h + 1) + (h + 3)) - ((2 * h) + 1)))) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_pos b104,if_neg b106,if_neg b107,if_neg b108,if_neg b109,if_neg b144,if_neg b145,if_pos b146,if_neg b148,if_neg b149,if_neg b150,if_pos b151,if_neg b152,if_neg b153,if_neg b154,if_pos b155]
    rw [v156]
    have b157 : (((3 * (h - (((h + 1) + (h + 3)) - ((2 * h) + 1)))) + 2) < ((3 * h) - 1)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150 b151 b152 b153 b154 b155; omega
    have v158 : rp2 h ((3 * (h - (((h + 1) + (h + 3)) - ((2 * h) + 1)))) + 2) = (((3 * (h - (((h + 1) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_pos b104,if_neg b106,if_neg b107,if_neg b108,if_neg b109,if_neg b144,if_neg b145,if_pos b146,if_neg b148,if_neg b149,if_neg b150,if_pos b151,if_neg b152,if_neg b153,if_neg b154,if_pos b155,if_pos b157]
    rw [v158]
    have b159 : ¬ ((((3 * (h - (((h + 1) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) = (3 * h)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150 b151 b152 b153 b154 b155 b157; omega
    have b160 : ¬ ((((3 * (h - (((h + 1) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) < 2) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150 b151 b152 b153 b154 b155 b157 b159; omega
    have v161 : m2 h (((3 * (h - (((h + 1) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) = ((((3 * (h - (((h + 1) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_pos b104,if_neg b106,if_neg b107,if_neg b108,if_neg b109,if_neg b144,if_neg b145,if_pos b146,if_neg b148,if_neg b149,if_neg b150,if_pos b151,if_neg b152,if_neg b153,if_neg b154,if_pos b155,if_pos b157,if_neg b159,if_neg b160]
    rw [v161]
    have b162 : ¬ (((((3 * (h - (((h + 1) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = 0) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150 b151 b152 b153 b154 b155 b157 b159 b160; omega
    have b163 : ¬ (((((3 * (h - (((h + 1) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = 1) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150 b151 b152 b153 b154 b155 b157 b159 b160 b162; omega
    have b164 : ¬ (((((3 * (h - (((h + 1) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = 2) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150 b151 b152 b153 b154 b155 b157 b159 b160 b162 b163; omega
    have b165 : (((((3 * (h - (((h + 1) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) < ((3 * h) - 6)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150 b151 b152 b153 b154 b155 b157 b159 b160 b162 b163 b164; omega
    have b166 : ¬ ((((((3 * (h - (((h + 1) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) % 3) = 0) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150 b151 b152 b153 b154 b155 b157 b159 b160 b162 b163 b164 b165; omega
    have b167 : ¬ ((((((3 * (h - (((h + 1) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) % 3) = 1) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150 b151 b152 b153 b154 b155 b157 b159 b160 b162 b163 b164 b165 b166; omega
    have v168 : e h ((((3 * (h - (((h + 1) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = (((((3 * (h - (((h + 1) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) + 4) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_pos b104,if_neg b106,if_neg b107,if_neg b108,if_neg b109,if_neg b144,if_neg b145,if_pos b146,if_neg b148,if_neg b149,if_neg b150,if_pos b151,if_neg b152,if_neg b153,if_neg b154,if_pos b155,if_pos b157,if_neg b159,if_neg b160,if_neg b162,if_neg b163,if_neg b164,if_pos b165,if_neg b166,if_neg b167]
    rw [v168]
    have b169 : ¬ ((i % 3) = 1) := by clear b1 b29 b63 b103 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150 b151 b152 b153 b154 b155 b157 b159 b160 b162 b163 b164 b165 b166 b167; omega
    have b170 : ¬ (i = ((3 * h) - 1)) := by clear b1 b29 b63 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150 b151 b152 b153 b154 b155 b157 b159 b160 b162 b163 b164 b165 b166 b167 b169; omega
    have b171 : ¬ (i = (3 * h)) := by clear b1 b29 b63 b104 b106 b107 b108 b109 b144 b145 b146 b148 b149 b150 b151 b152 b153 b154 b155 b157 b159 b160 b162 b163 b164 b165 b166 b167 b169 b170; omega
    have b172 : ¬ ((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b148 b149 b150 b151 b152 b153 b154 b155 b157 b159 b160 b162 b163 b164 b165 b166 b167 b169 b170 b171; omega
    have b173 : ¬ (((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) - ((2 * h) + 1)) = 0) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b148 b149 b150 b151 b152 b153 b154 b155 b157 b159 b160 b162 b163 b164 b165 b166 b167 b169 b170 b171; omega
    have b174 : ¬ (((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) - ((2 * h) + 1)) = 1) := by clear b1 b29 b63 b103 b106 b107 b108 b109 b144 b145 b148 b149 b150 b151 b152 b153 b154 b155 b157 b159 b160 b162 b163 b164 b165 b166 b167 b169 b170 b171 b172 b173; omega
    have b175 : ¬ (((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) - ((2 * h) + 1)) = 2) := by clear b1 b29 b63 b103 b104 b106 b107 b108 b109 b144 b145 b148 b149 b150 b151 b152 b153 b154 b155 b157 b159 b160 b162 b163 b164 b165 b166 b167 b169 b170 b171 b172 b173 b174; omega
    have b176 : ((((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) - ((2 * h) + 1)) % 2) = 1) := by clear b1 b29 b63 b103 b106 b107 b108 b109 b144 b145 b148 b149 b150 b151 b152 b153 b154 b155 b157 b159 b160 b162 b163 b164 b165 b166 b167 b169 b170 b171 b173 b174 b175; omega
    have v177 : xp h i = (3 * (h - ((((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) - ((2 * h) + 1)) - 1) / 2))) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_pos b104,if_neg b106,if_neg b107,if_neg b108,if_neg b109,if_neg b144,if_neg b145,if_pos b146,if_neg b148,if_neg b149,if_neg b150,if_pos b151,if_neg b152,if_neg b153,if_neg b154,if_pos b155,if_pos b157,if_neg b159,if_neg b160,if_neg b162,if_neg b163,if_neg b164,if_pos b165,if_neg b166,if_neg b167,if_neg b169,if_neg b170,if_neg b171,if_neg b172,if_neg b173,if_neg b174,if_neg b175,if_pos b176]
    rw [v177]
    all_goals (clear b1 b29 b63 b103 b106 b107 b108 b109 b144 b145 b148 b149 b150 b151 b152 b153 b154 b155 b157 b159 b160 b162 b163 b164 b165 b166 b167 b169 b170 b171 b174 b175 b176; omega)
end FamilyArith538
