import FamilyArithDefs538
namespace FamilyArith538
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part5 (h i : ℕ) (hh : 5≤h) (hi : i≤3*h) (b1 : ¬ (i = 0)) (b29 : ¬ (i = 1)) (b63 : ¬ (i = 2)) (b103 : (i < ((3 * h) - 6))) (b104 : ¬ ((i % 3) = 0)) (b178 : ((i % 3) = 1)) :
    e h (m2 h (rp2 h (lm h (e h (e h i))))) = xp h i := by
  have v179 : e h i = (i + 6) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178]
  rw [v179]
  have b180 : ¬ ((i + 6) = 0) := by clear b1 b29 b63 b103 b104 b178; omega
  have b181 : ¬ ((i + 6) = 1) := by clear b1 b29 b63 b103 b104 b178 b180; omega
  have b182 : ¬ ((i + 6) = 2) := by clear b1 b29 b63 b103 b104 b178 b180 b181; omega
  by_cases b183 : ((i + 6) < ((3 * h) - 6))
  · skip
    have b184 : ¬ (((i + 6) % 3) = 0) := by clear b1 b29 b63 b103 b178 b180 b181 b182 b183; omega
    have b185 : (((i + 6) % 3) = 1) := by clear b1 b29 b63 b103 b104 b180 b181 b182 b183 b184; omega
    have v186 : e h (i + 6) = ((i + 6) + 6) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_pos b183,if_neg b184,if_pos b185]
    rw [v186]
    have b187 : ((((i + 6) + 6) % 3) = 1) := by clear b1 b29 b63 b103 b104 b180 b181 b182 b183 b184 b185; omega
    have b188 : ¬ (((i + 6) + 6) = 1) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b184 b185 b187; omega
    have b189 : (((h - ((((i + 6) + 6) - 1) / 3)) + 3) < h) := by clear b103 b104 b178 b180 b181 b182 b184 b185 b187 b188; omega
    have b190 : ¬ (((h - ((((i + 6) + 6) - 1) / 3)) + 3) = 0) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b184 b185 b187 b188 b189; omega
    have v191 : lm h ((i + 6) + 6) = ((3 * (h - ((h - ((((i + 6) + 6) - 1) / 3)) + 3))) + 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_pos b183,if_neg b184,if_pos b185,if_pos b187,if_neg b188,if_pos b189,if_neg b190]
    rw [v191]
    have b192 : (((3 * (h - ((h - ((((i + 6) + 6) - 1) / 3)) + 3))) + 1) < ((3 * h) - 1)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b184 b185 b187 b188 b190; omega
    have v193 : rp2 h ((3 * (h - ((h - ((((i + 6) + 6) - 1) / 3)) + 3))) + 1) = (((3 * (h - ((h - ((((i + 6) + 6) - 1) / 3)) + 3))) + 1) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_pos b183,if_neg b184,if_pos b185,if_pos b187,if_neg b188,if_pos b189,if_neg b190,if_pos b192]
    rw [v193]
    have b194 : ¬ ((((3 * (h - ((h - ((((i + 6) + 6) - 1) / 3)) + 3))) + 1) + 2) = (3 * h)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b184 b185 b187 b188 b190 b192; omega
    have b195 : ¬ ((((3 * (h - ((h - ((((i + 6) + 6) - 1) / 3)) + 3))) + 1) + 2) < 2) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b184 b185 b187 b188 b189 b190 b192 b194; omega
    have v196 : m2 h (((3 * (h - ((h - ((((i + 6) + 6) - 1) / 3)) + 3))) + 1) + 2) = ((((3 * (h - ((h - ((((i + 6) + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_pos b183,if_neg b184,if_pos b185,if_pos b187,if_neg b188,if_pos b189,if_neg b190,if_pos b192,if_neg b194,if_neg b195]
    rw [v196]
    have b197 : ¬ (((((3 * (h - ((h - ((((i + 6) + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) = 0) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b184 b185 b187 b188 b189 b190 b192 b194 b195; omega
    have b198 : ¬ (((((3 * (h - ((h - ((((i + 6) + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) = 1) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b184 b185 b187 b188 b190 b192 b194 b195 b197; omega
    have b199 : ¬ (((((3 * (h - ((h - ((((i + 6) + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) = 2) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b184 b185 b187 b188 b189 b190 b192 b194 b195 b197 b198; omega
    have b200 : (((((3 * (h - ((h - ((((i + 6) + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) < ((3 * h) - 6)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b184 b185 b187 b188 b189 b190 b192 b194 b195 b197 b199; omega
    have b201 : ¬ ((((((3 * (h - ((h - ((((i + 6) + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) % 3) = 0) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b184 b185 b187 b188 b189 b190 b192 b194 b195 b197 b198 b199 b200; omega
    have b202 : ((((((3 * (h - ((h - ((((i + 6) + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) % 3) = 1) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b184 b185 b187 b188 b189 b190 b192 b194 b195 b197 b198 b199 b200 b201; omega
    have v203 : e h ((((3 * (h - ((h - ((((i + 6) + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) = (((((3 * (h - ((h - ((((i + 6) + 6) - 1) / 3)) + 3))) + 1) + 2) - 2) + 6) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_pos b183,if_neg b184,if_pos b185,if_pos b187,if_neg b188,if_pos b189,if_neg b190,if_pos b192,if_neg b194,if_neg b195,if_neg b197,if_neg b198,if_neg b199,if_pos b200,if_neg b201,if_pos b202]
    rw [v203]
    have b204 : ¬ (((h - ((i - 1) / 3)) + (h - 3)) < h) := by clear b29 b63 b103 b104 b178 b180 b181 b182 b184 b185 b187 b188 b189 b190 b192 b194 b195 b197 b198 b199 b200 b201 b202; omega
    have b205 : ¬ ((((h - ((i - 1) / 3)) + (h - 3)) - h) = 0) := by clear b29 b63 b103 b104 b178 b180 b181 b182 b184 b185 b187 b188 b189 b190 b192 b194 b195 b197 b198 b199 b200 b201 b202; omega
    have v206 : xp h i = ((3 * (h - (((h - ((i - 1) / 3)) + (h - 3)) - h))) + 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_pos b183,if_neg b184,if_pos b185,if_pos b187,if_neg b188,if_pos b189,if_neg b190,if_pos b192,if_neg b194,if_neg b195,if_neg b197,if_neg b198,if_neg b199,if_pos b200,if_neg b201,if_pos b202,if_neg b204,if_neg b205]
    rw [v206]
    all_goals (clear b103 b104 b178 b180 b181 b182 b184 b185 b187 b188 b189 b190 b192 b194 b195 b197 b199 b200 b201 b202 b205; omega)
  · skip
    have b207 : ¬ ((i + 6) = ((3 * h) - 6)) := by clear b1 b29 b63 b103 b180 b181 b182; omega
    by_cases b208 : ((i + 6) = ((3 * h) - 5))
    · skip
      have v209 : e h (i + 6) = 1 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_neg b183,if_neg b207,if_pos b208]
      rw [v209]
      have b210 : ((1 % 3) = 1) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208; omega
      have b211 : (1 = 1) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b210; omega
      have b212 : ((0 + 3) < h) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b210 b211; omega
      have b213 : ¬ ((0 + 3) = 0) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b210 b211 b212; omega
      have v214 : lm h 1 = ((3 * (h - (0 + 3))) + 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_neg b183,if_neg b207,if_pos b208,if_pos b210,if_pos b211,if_pos b212,if_neg b213]
      rw [v214]
      have b215 : (((3 * (h - (0 + 3))) + 1) < ((3 * h) - 1)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b210 b211 b212 b213; omega
      have v216 : rp2 h ((3 * (h - (0 + 3))) + 1) = (((3 * (h - (0 + 3))) + 1) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_neg b183,if_neg b207,if_pos b208,if_pos b210,if_pos b211,if_pos b212,if_neg b213,if_pos b215]
      rw [v216]
      have b217 : ¬ ((((3 * (h - (0 + 3))) + 1) + 2) = (3 * h)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b210 b211 b212 b213 b215; omega
      have b218 : ¬ ((((3 * (h - (0 + 3))) + 1) + 2) < 2) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b210 b211 b212 b213 b215 b217; omega
      have v219 : m2 h (((3 * (h - (0 + 3))) + 1) + 2) = ((((3 * (h - (0 + 3))) + 1) + 2) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_neg b183,if_neg b207,if_pos b208,if_pos b210,if_pos b211,if_pos b212,if_neg b213,if_pos b215,if_neg b217,if_neg b218]
      rw [v219]
      have b220 : ¬ (((((3 * (h - (0 + 3))) + 1) + 2) - 2) = 0) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b210 b211 b212 b213 b215 b217 b218; omega
      have b221 : ¬ (((((3 * (h - (0 + 3))) + 1) + 2) - 2) = 1) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b210 b211 b212 b213 b215 b217 b218 b220; omega
      have b222 : ¬ (((((3 * (h - (0 + 3))) + 1) + 2) - 2) = 2) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b210 b211 b212 b213 b215 b217 b218 b220 b221; omega
      have b223 : (((((3 * (h - (0 + 3))) + 1) + 2) - 2) < ((3 * h) - 6)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b210 b211 b212 b213 b215 b217 b218 b220 b221 b222; omega
      have b224 : ¬ ((((((3 * (h - (0 + 3))) + 1) + 2) - 2) % 3) = 0) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b210 b211 b212 b213 b215 b217 b218 b220 b221 b222 b223; omega
      have b225 : ((((((3 * (h - (0 + 3))) + 1) + 2) - 2) % 3) = 1) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b210 b211 b212 b213 b215 b217 b218 b220 b221 b222 b223 b224; omega
      have v226 : e h ((((3 * (h - (0 + 3))) + 1) + 2) - 2) = (((((3 * (h - (0 + 3))) + 1) + 2) - 2) + 6) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_neg b183,if_neg b207,if_pos b208,if_pos b210,if_pos b211,if_pos b212,if_neg b213,if_pos b215,if_neg b217,if_neg b218,if_neg b220,if_neg b221,if_neg b222,if_pos b223,if_neg b224,if_pos b225]
      rw [v226]
      have b227 : ¬ (((h - ((i - 1) / 3)) + (h - 3)) < h) := by clear b29 b63 b104 b178 b180 b181 b182 b183 b207 b208 b210 b211 b212 b213 b215 b217 b218 b220 b221 b222 b223 b224 b225; omega
      have b228 : ¬ ((((h - ((i - 1) / 3)) + (h - 3)) - h) = 0) := by clear b29 b63 b104 b178 b180 b181 b182 b183 b207 b210 b211 b212 b213 b215 b217 b218 b220 b221 b222 b223 b224 b225; omega
      have v229 : xp h i = ((3 * (h - (((h - ((i - 1) / 3)) + (h - 3)) - h))) + 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_neg b183,if_neg b207,if_pos b208,if_pos b210,if_pos b211,if_pos b212,if_neg b213,if_pos b215,if_neg b217,if_neg b218,if_neg b220,if_neg b221,if_neg b222,if_pos b223,if_neg b224,if_pos b225,if_neg b227,if_neg b228]
      rw [v229]
      all_goals (clear b29 b63 b104 b178 b180 b181 b182 b208 b210 b211 b212 b213 b215 b217 b218 b220 b221 b222 b223 b224 b225; omega)
    · skip
      have b230 : ¬ ((i + 6) = ((3 * h) - 4)) := by clear b1 b29 b63 b103 b180 b181 b182 b183 b207 b208; omega
      have b231 : ¬ ((i + 6) = ((3 * h) - 3)) := by clear b1 b29 b63 b103 b180 b181 b182 b183 b207 b208 b230; omega
      have b232 : ((i + 6) = ((3 * h) - 2)) := by clear b1 b29 b63 b180 b181 b182; omega
      have v233 : e h (i + 6) = 3 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_neg b183,if_neg b207,if_neg b208,if_neg b230,if_neg b231,if_pos b232]
      rw [v233]
      have b234 : ¬ ((3 % 3) = 1) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232; omega
      have b235 : ¬ (3 = 0) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234; omega
      have b236 : ¬ (3 = (3 * h)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235; omega
      have b237 : ¬ (3 = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236; omega
      have b238 : ¬ ((3 % 3) = 2) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237; omega
      have b239 : ¬ (((((2 * h) + 1) - (3 / 3)) + (h + 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238; omega
      have b240 : ¬ ((((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)) = 0) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238; omega
      have b241 : ¬ ((((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)) = 1) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238 b239 b240; omega
      have b242 : ¬ ((((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)) < (h + 1)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238 b240 b241; omega
      have b243 : ¬ ((((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)) = (h + 1)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238 b240 b241 b242; omega
      have v244 : lm h 3 = (3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_neg b183,if_neg b207,if_neg b208,if_neg b230,if_neg b231,if_pos b232,if_neg b234,if_neg b235,if_neg b236,if_neg b237,if_neg b238,if_neg b239,if_neg b240,if_neg b241,if_neg b242,if_neg b243]
      rw [v244]
      have b245 : ((3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) < ((3 * h) - 1)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238 b240 b241; omega
      have v246 : rp2 h (3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) = ((3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_neg b183,if_neg b207,if_neg b208,if_neg b230,if_neg b231,if_pos b232,if_neg b234,if_neg b235,if_neg b236,if_neg b237,if_neg b238,if_neg b239,if_neg b240,if_neg b241,if_neg b242,if_neg b243,if_pos b245]
      rw [v246]
      have b247 : ¬ (((3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) = (3 * h)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238 b239 b240 b241 b242 b243 b245; omega
      have b248 : ¬ (((3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) < 2) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238 b239 b240 b241 b242 b243 b245 b247; omega
      have v249 : m2 h ((3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) = (((3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_neg b183,if_neg b207,if_neg b208,if_neg b230,if_neg b231,if_pos b232,if_neg b234,if_neg b235,if_neg b236,if_neg b237,if_neg b238,if_neg b239,if_neg b240,if_neg b241,if_neg b242,if_neg b243,if_pos b245,if_neg b247,if_neg b248]
      rw [v249]
      have b250 : ¬ ((((3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) - 2) = 0) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238 b240 b241 b242 b243 b245 b247 b248; omega
      have b251 : ¬ ((((3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) - 2) = 1) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238 b239 b240 b241 b242 b243 b245 b247 b248 b250; omega
      have b252 : ¬ ((((3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) - 2) = 2) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238 b239 b240 b241 b242 b243 b245 b247 b248 b250 b251; omega
      have b253 : ¬ ((((3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) - 2) < ((3 * h) - 6)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238 b240 b241 b242 b243 b245 b247 b248 b251 b252; omega
      have b254 : ¬ ((((3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) - 2) = ((3 * h) - 6)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238 b240 b241 b242 b243 b245 b247 b248 b251 b252 b253; omega
      have b255 : ¬ ((((3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) - 2) = ((3 * h) - 5)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238 b240 b241 b242 b243 b245 b247 b248 b251 b252 b253 b254; omega
      have b256 : ¬ ((((3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) - 2) = ((3 * h) - 4)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238 b240 b241 b242 b243 b245 b247 b248 b251 b252 b253 b254 b255; omega
      have b257 : ((((3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) - 2) = ((3 * h) - 3)) := by clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238 b240 b241 b245 b247 b248 b251 b252 b253 b254 b255 b256; omega
      have v258 : e h (((3 * (((2 * h) + 1) - (((((2 * h) + 1) - (3 / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) - 2) = 0 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_neg b183,if_neg b207,if_neg b208,if_neg b230,if_neg b231,if_pos b232,if_neg b234,if_neg b235,if_neg b236,if_neg b237,if_neg b238,if_neg b239,if_neg b240,if_neg b241,if_neg b242,if_neg b243,if_pos b245,if_neg b247,if_neg b248,if_neg b250,if_neg b251,if_neg b252,if_neg b253,if_neg b254,if_neg b255,if_neg b256,if_pos b257]
      rw [v258]
      have b259 : ¬ (((h - ((i - 1) / 3)) + (h - 3)) < h) := by clear b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b234 b235 b236 b237 b238 b239 b240 b241 b242 b243 b245 b247 b248 b250 b251 b252 b253 b254 b255 b256 b257; omega
      have b260 : ((((h - ((i - 1) / 3)) + (h - 3)) - h) = 0) := by clear b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b234 b235 b236 b237 b238 b239 b240 b241 b242 b243 b245 b247 b248 b250 b251 b252 b253 b254 b255 b256 b257; omega
      have v261 : xp h i = 0 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_pos b178,if_neg b180,if_neg b181,if_neg b182,if_neg b183,if_neg b207,if_neg b208,if_neg b230,if_neg b231,if_pos b232,if_neg b234,if_neg b235,if_neg b236,if_neg b237,if_neg b238,if_neg b239,if_neg b240,if_neg b241,if_neg b242,if_neg b243,if_pos b245,if_neg b247,if_neg b248,if_neg b250,if_neg b251,if_neg b252,if_neg b253,if_neg b254,if_neg b255,if_neg b256,if_pos b257,if_neg b259,if_pos b260]
      rw [v261]
      all_goals (clear b1 b29 b63 b103 b104 b178 b180 b181 b182 b183 b207 b208 b230 b231 b232 b234 b235 b236 b237 b238 b239 b240 b241 b242 b243 b245 b247 b248 b250 b251 b252 b253 b254 b255 b256 b257 b259 b260; omega)
end FamilyArith538
