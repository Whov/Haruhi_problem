import FamilyArithDefs538
namespace FamilyArith538
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part6 (h i : ℕ) (hh : 5≤h) (hi : i≤3*h) (b1 : ¬ (i = 0)) (b29 : ¬ (i = 1)) (b63 : ¬ (i = 2)) (b103 : (i < ((3 * h) - 6))) (b104 : ¬ ((i % 3) = 0)) (b178 : ¬ ((i % 3) = 1)) :
    e h (m2 h (rp2 h (lm h (e h (e h i))))) = xp h i := by
  have v262 : e h i = (i + 4) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178]
  rw [v262]
  have b263 : ¬ ((i + 4) = 0) := by clear b1 b29 b63 b103 b104 b178; omega
  have b264 : ¬ ((i + 4) = 1) := by clear b1 b29 b63 b103 b104 b178 b263; omega
  have b265 : ¬ ((i + 4) = 2) := by clear b1 b29 b63 b103 b104 b178 b263 b264; omega
  by_cases b266 : ((i + 4) < ((3 * h) - 6))
  · skip
    have b267 : (((i + 4) % 3) = 0) := by clear b1 b29 b63 b103 b263 b264 b265 b266; omega
    have v268 : e h (i + 4) = ((i + 4) + 5) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_pos b266,if_pos b267]
    rw [v268]
    have b269 : ¬ ((((i + 4) + 5) % 3) = 1) := by clear b1 b29 b63 b103 b104 b263 b264 b265 b266 b267; omega
    have b270 : ¬ (((i + 4) + 5) = 0) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b267 b269; omega
    have b271 : ¬ (((i + 4) + 5) = (3 * h)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b267 b269 b270; omega
    have b272 : ¬ (((i + 4) + 5) = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b267 b269 b270 b271; omega
    have b273 : ((((i + 4) + 5) % 3) = 2) := by clear b1 b29 b63 b103 b263 b264 b265 b266 b267 b269 b270 b271 b272; omega
    have b274 : (((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)) < ((2 * h) + 1)) := by clear b103 b104 b178 b263 b264 b265 b267 b269 b270 b271 b272 b273; omega
    have b275 : ¬ (((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)) = 0) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b267 b269 b270 b271 b272 b273 b274; omega
    have b276 : ¬ (((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)) = 1) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b267 b269 b270 b271 b272 b273 b274 b275; omega
    have b277 : ¬ (((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)) < (h + 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b267 b269 b270 b271 b272 b273 b274 b275 b276; omega
    have b278 : ¬ (((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)) = (h + 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b267 b269 b270 b271 b272 b273 b274 b275 b276 b277; omega
    have v279 : lm h ((i + 4) + 5) = (3 * (((2 * h) + 1) - ((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)))) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_pos b266,if_pos b267,if_neg b269,if_neg b270,if_neg b271,if_neg b272,if_pos b273,if_pos b274,if_neg b275,if_neg b276,if_neg b277,if_neg b278]
    rw [v279]
    have b280 : ((3 * (((2 * h) + 1) - ((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)))) < ((3 * h) - 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b267 b269 b270 b271 b272 b273 b275 b276 b277 b278; omega
    have v281 : rp2 h (3 * (((2 * h) + 1) - ((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)))) = ((3 * (((2 * h) + 1) - ((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)))) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_pos b266,if_pos b267,if_neg b269,if_neg b270,if_neg b271,if_neg b272,if_pos b273,if_pos b274,if_neg b275,if_neg b276,if_neg b277,if_neg b278,if_pos b280]
    rw [v281]
    have b282 : ¬ (((3 * (((2 * h) + 1) - ((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)))) + 2) = (3 * h)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b267 b269 b270 b271 b272 b273 b274 b275 b276 b277 b278 b280; omega
    have b283 : ¬ (((3 * (((2 * h) + 1) - ((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)))) + 2) < 2) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b267 b269 b270 b271 b272 b273 b274 b275 b276 b277 b278 b280 b282; omega
    have v284 : m2 h ((3 * (((2 * h) + 1) - ((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)))) + 2) = (((3 * (((2 * h) + 1) - ((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)))) + 2) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_pos b266,if_pos b267,if_neg b269,if_neg b270,if_neg b271,if_neg b272,if_pos b273,if_pos b274,if_neg b275,if_neg b276,if_neg b277,if_neg b278,if_pos b280,if_neg b282,if_neg b283]
    rw [v284]
    have b285 : ¬ ((((3 * (((2 * h) + 1) - ((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)))) + 2) - 2) = 0) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b267 b269 b270 b271 b272 b273 b275 b276 b277 b278 b280 b282 b283; omega
    have b286 : ¬ ((((3 * (((2 * h) + 1) - ((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)))) + 2) - 2) = 1) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b267 b269 b270 b271 b272 b273 b274 b275 b276 b277 b278 b280 b282 b283 b285; omega
    have b287 : ¬ ((((3 * (((2 * h) + 1) - ((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)))) + 2) - 2) = 2) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b267 b269 b270 b271 b272 b273 b274 b275 b276 b277 b278 b280 b282 b283 b285 b286; omega
    have b288 : ((((3 * (((2 * h) + 1) - ((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)))) + 2) - 2) < ((3 * h) - 6)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b267 b269 b270 b271 b272 b273 b274 b275 b276 b277 b278 b280 b282 b283 b286 b287; omega
    have b289 : (((((3 * (((2 * h) + 1) - ((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)))) + 2) - 2) % 3) = 0) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b267 b269 b270 b271 b272 b273 b274 b275 b276 b277 b278 b280 b282 b283 b285 b286 b287 b288; omega
    have v290 : e h (((3 * (((2 * h) + 1) - ((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)))) + 2) - 2) = ((((3 * (((2 * h) + 1) - ((h - ((((i + 4) + 5) - 2) / 3)) + (h + 3)))) + 2) - 2) + 5) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_pos b266,if_pos b267,if_neg b269,if_neg b270,if_neg b271,if_neg b272,if_pos b273,if_pos b274,if_neg b275,if_neg b276,if_neg b277,if_neg b278,if_pos b280,if_neg b282,if_neg b283,if_neg b285,if_neg b286,if_neg b287,if_pos b288,if_pos b289]
    rw [v290]
    have b291 : ¬ (i = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b267 b269 b270 b271 b272 b273 b274 b275 b276 b277 b278 b280 b282 b283 b285 b286 b287 b288 b289; omega
    have b292 : ¬ (i = (3 * h)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b267 b269 b270 b271 b272 b273 b274 b275 b276 b277 b278 b280 b282 b283 b285 b286 b287 b288 b289 b291; omega
    have b293 : ¬ ((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b267 b269 b270 b271 b272 b273 b274 b275 b276 b277 b278 b280 b282 b283 b285 b286 b287 b288 b289 b291 b292; omega
    have b294 : ¬ (((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) = 0) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b267 b269 b270 b271 b272 b273 b274 b275 b276 b277 b278 b280 b282 b283 b285 b286 b287 b288 b289 b291 b292; omega
    have b295 : ¬ (((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) = 1) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b267 b269 b270 b271 b272 b273 b274 b275 b276 b277 b278 b280 b282 b283 b285 b286 b287 b288 b289 b291 b292 b293 b294; omega
    have b296 : ¬ (((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) = 2) := by clear b1 b29 b63 b103 b178 b263 b264 b265 b267 b269 b270 b271 b272 b274 b275 b276 b277 b278 b280 b282 b283 b285 b286 b287 b288 b289 b291 b292 b293 b294 b295; omega
    have b297 : ¬ ((((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) % 2) = 1) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b267 b269 b270 b271 b272 b273 b274 b275 b276 b277 b278 b280 b282 b283 b285 b286 b287 b288 b289 b291 b294 b295 b296; omega
    have v298 : xp h i = ((3 * (h - ((((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) - 2) / 2))) - 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_pos b266,if_pos b267,if_neg b269,if_neg b270,if_neg b271,if_neg b272,if_pos b273,if_pos b274,if_neg b275,if_neg b276,if_neg b277,if_neg b278,if_pos b280,if_neg b282,if_neg b283,if_neg b285,if_neg b286,if_neg b287,if_pos b288,if_pos b289,if_neg b291,if_neg b292,if_neg b293,if_neg b294,if_neg b295,if_neg b296,if_neg b297]
    rw [v298]
    all_goals (clear b103 b104 b178 b263 b264 b265 b269 b270 b271 b272 b273 b274 b275 b276 b277 b278 b280 b282 b283 b286 b287 b288 b289 b291 b292 b296 b297; omega)
  · skip
    by_cases b299 : ((i + 4) = ((3 * h) - 6))
    · skip
      have v300 : e h (i + 4) = (3 * h) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_neg b266,if_pos b299]
      rw [v300]
      have b301 : ¬ (((3 * h) % 3) = 1) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299; omega
      have b302 : ¬ ((3 * h) = 0) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b301; omega
      have b303 : ((3 * h) = (3 * h)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b301 b302; omega
      have b304 : ((1 + (h + 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b301 b302 b303; omega
      have b305 : ¬ ((1 + (h + 3)) = 0) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b301 b302 b303 b304; omega
      have b306 : ¬ ((1 + (h + 3)) = 1) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b301 b302 b303 b304 b305; omega
      have b307 : ¬ ((1 + (h + 3)) < (h + 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b301 b302 b303 b304 b305 b306; omega
      have b308 : ¬ ((1 + (h + 3)) = (h + 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b301 b302 b303 b304 b305 b306 b307; omega
      have v309 : lm h (3 * h) = (3 * (((2 * h) + 1) - (1 + (h + 3)))) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_neg b266,if_pos b299,if_neg b301,if_neg b302,if_pos b303,if_pos b304,if_neg b305,if_neg b306,if_neg b307,if_neg b308]
      rw [v309]
      have b310 : ((3 * (((2 * h) + 1) - (1 + (h + 3)))) < ((3 * h) - 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b301 b302 b303 b304 b305 b306 b307 b308; omega
      have v311 : rp2 h (3 * (((2 * h) + 1) - (1 + (h + 3)))) = ((3 * (((2 * h) + 1) - (1 + (h + 3)))) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_neg b266,if_pos b299,if_neg b301,if_neg b302,if_pos b303,if_pos b304,if_neg b305,if_neg b306,if_neg b307,if_neg b308,if_pos b310]
      rw [v311]
      have b312 : ¬ (((3 * (((2 * h) + 1) - (1 + (h + 3)))) + 2) = (3 * h)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b301 b302 b303 b304 b305 b306 b307 b308 b310; omega
      have b313 : ¬ (((3 * (((2 * h) + 1) - (1 + (h + 3)))) + 2) < 2) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b301 b302 b303 b304 b305 b306 b307 b308 b310 b312; omega
      have v314 : m2 h ((3 * (((2 * h) + 1) - (1 + (h + 3)))) + 2) = (((3 * (((2 * h) + 1) - (1 + (h + 3)))) + 2) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_neg b266,if_pos b299,if_neg b301,if_neg b302,if_pos b303,if_pos b304,if_neg b305,if_neg b306,if_neg b307,if_neg b308,if_pos b310,if_neg b312,if_neg b313]
      rw [v314]
      have b315 : ¬ ((((3 * (((2 * h) + 1) - (1 + (h + 3)))) + 2) - 2) = 0) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b301 b302 b303 b304 b305 b306 b307 b308 b310 b312 b313; omega
      have b316 : ¬ ((((3 * (((2 * h) + 1) - (1 + (h + 3)))) + 2) - 2) = 1) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b301 b302 b303 b304 b305 b306 b307 b308 b310 b312 b313 b315; omega
      have b317 : ¬ ((((3 * (((2 * h) + 1) - (1 + (h + 3)))) + 2) - 2) = 2) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b301 b302 b303 b304 b305 b306 b307 b308 b310 b312 b313 b315 b316; omega
      have b318 : ((((3 * (((2 * h) + 1) - (1 + (h + 3)))) + 2) - 2) < ((3 * h) - 6)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b301 b302 b303 b304 b305 b306 b307 b308 b310 b312 b313 b315 b316 b317; omega
      have b319 : (((((3 * (((2 * h) + 1) - (1 + (h + 3)))) + 2) - 2) % 3) = 0) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b301 b302 b303 b304 b305 b306 b307 b308 b310 b312 b313 b315 b316 b317 b318; omega
      have v320 : e h (((3 * (((2 * h) + 1) - (1 + (h + 3)))) + 2) - 2) = ((((3 * (((2 * h) + 1) - (1 + (h + 3)))) + 2) - 2) + 5) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_neg b266,if_pos b299,if_neg b301,if_neg b302,if_pos b303,if_pos b304,if_neg b305,if_neg b306,if_neg b307,if_neg b308,if_pos b310,if_neg b312,if_neg b313,if_neg b315,if_neg b316,if_neg b317,if_pos b318,if_pos b319]
      rw [v320]
      have b321 : ¬ (i = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b301 b302 b303 b304 b305 b306 b307 b308 b310 b312 b313 b315 b316 b317 b318 b319; omega
      have b322 : ¬ (i = (3 * h)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b301 b302 b303 b304 b305 b306 b307 b308 b310 b312 b313 b315 b316 b317 b318 b319 b321; omega
      have b323 : ¬ ((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b301 b302 b303 b304 b305 b306 b307 b308 b310 b312 b313 b315 b316 b317 b318 b319 b321 b322; omega
      have b324 : ¬ (((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) = 0) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b301 b302 b303 b304 b305 b306 b307 b308 b310 b312 b313 b315 b316 b317 b318 b319 b321 b322; omega
      have b325 : ¬ (((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) = 1) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b301 b302 b303 b304 b305 b306 b307 b308 b310 b312 b313 b315 b316 b317 b318 b319 b321 b322 b323 b324; omega
      have b326 : ¬ (((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) = 2) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b301 b302 b303 b304 b305 b306 b307 b308 b310 b312 b313 b315 b316 b317 b318 b319 b321 b322 b323 b324 b325; omega
      have b327 : ¬ ((((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) % 2) = 1) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b301 b302 b303 b304 b305 b306 b307 b308 b310 b312 b313 b315 b316 b317 b318 b319 b321 b322 b324 b325 b326; omega
      have v328 : xp h i = ((3 * (h - ((((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) - 2) / 2))) - 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_neg b266,if_pos b299,if_neg b301,if_neg b302,if_pos b303,if_pos b304,if_neg b305,if_neg b306,if_neg b307,if_neg b308,if_pos b310,if_neg b312,if_neg b313,if_neg b315,if_neg b316,if_neg b317,if_pos b318,if_pos b319,if_neg b321,if_neg b322,if_neg b323,if_neg b324,if_neg b325,if_neg b326,if_neg b327]
      rw [v328]
      all_goals (clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b301 b302 b303 b304 b305 b306 b307 b308 b310 b312 b313 b315 b316 b317 b318 b319 b321 b322 b326 b327; omega)
    · skip
      have b329 : ¬ ((i + 4) = ((3 * h) - 5)) := by clear b1 b29 b63 b103 b263 b264 b265 b266 b299; omega
      have b330 : ¬ ((i + 4) = ((3 * h) - 4)) := by clear b1 b29 b63 b103 b263 b264 b265 b266 b299 b329; omega
      have b331 : ((i + 4) = ((3 * h) - 3)) := by clear b1 b29 b63 b104 b178 b263 b264 b265; omega
      have v332 : e h (i + 4) = 0 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_neg b266,if_neg b299,if_neg b329,if_neg b330,if_pos b331]
      rw [v332]
      have b333 : ¬ ((0 % 3) = 1) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331; omega
      have b334 : (0 = 0) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333; omega
      have b335 : ((0 + (h + 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333 b334; omega
      have b336 : ¬ ((0 + (h + 3)) = 0) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333 b334 b335; omega
      have b337 : ¬ ((0 + (h + 3)) = 1) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333 b334 b335 b336; omega
      have b338 : ¬ ((0 + (h + 3)) < (h + 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333 b334 b335 b336 b337; omega
      have b339 : ¬ ((0 + (h + 3)) = (h + 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333 b334 b335 b336 b337 b338; omega
      have v340 : lm h 0 = (3 * (((2 * h) + 1) - (0 + (h + 3)))) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_neg b266,if_neg b299,if_neg b329,if_neg b330,if_pos b331,if_neg b333,if_pos b334,if_pos b335,if_neg b336,if_neg b337,if_neg b338,if_neg b339]
      rw [v340]
      have b341 : ((3 * (((2 * h) + 1) - (0 + (h + 3)))) < ((3 * h) - 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333 b334 b335 b336 b337 b338 b339; omega
      have v342 : rp2 h (3 * (((2 * h) + 1) - (0 + (h + 3)))) = ((3 * (((2 * h) + 1) - (0 + (h + 3)))) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_neg b266,if_neg b299,if_neg b329,if_neg b330,if_pos b331,if_neg b333,if_pos b334,if_pos b335,if_neg b336,if_neg b337,if_neg b338,if_neg b339,if_pos b341]
      rw [v342]
      have b343 : ¬ (((3 * (((2 * h) + 1) - (0 + (h + 3)))) + 2) = (3 * h)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333 b334 b335 b336 b337 b338 b339 b341; omega
      have b344 : ¬ (((3 * (((2 * h) + 1) - (0 + (h + 3)))) + 2) < 2) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333 b334 b335 b336 b337 b338 b339 b341 b343; omega
      have v345 : m2 h ((3 * (((2 * h) + 1) - (0 + (h + 3)))) + 2) = (((3 * (((2 * h) + 1) - (0 + (h + 3)))) + 2) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_neg b266,if_neg b299,if_neg b329,if_neg b330,if_pos b331,if_neg b333,if_pos b334,if_pos b335,if_neg b336,if_neg b337,if_neg b338,if_neg b339,if_pos b341,if_neg b343,if_neg b344]
      rw [v345]
      have b346 : ¬ ((((3 * (((2 * h) + 1) - (0 + (h + 3)))) + 2) - 2) = 0) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333 b334 b335 b336 b337 b338 b339 b341 b343 b344; omega
      have b347 : ¬ ((((3 * (((2 * h) + 1) - (0 + (h + 3)))) + 2) - 2) = 1) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333 b334 b335 b336 b337 b338 b339 b341 b343 b344 b346; omega
      have b348 : ¬ ((((3 * (((2 * h) + 1) - (0 + (h + 3)))) + 2) - 2) = 2) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333 b334 b335 b336 b337 b338 b339 b341 b343 b344 b346 b347; omega
      have b349 : ¬ ((((3 * (((2 * h) + 1) - (0 + (h + 3)))) + 2) - 2) < ((3 * h) - 6)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333 b334 b335 b336 b337 b338 b339 b341 b343 b344 b346 b347 b348; omega
      have b350 : ((((3 * (((2 * h) + 1) - (0 + (h + 3)))) + 2) - 2) = ((3 * h) - 6)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333 b334 b335 b336 b337 b338 b339 b341 b343 b344 b346 b347 b348; omega
      have v351 : e h (((3 * (((2 * h) + 1) - (0 + (h + 3)))) + 2) - 2) = (3 * h) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_neg b266,if_neg b299,if_neg b329,if_neg b330,if_pos b331,if_neg b333,if_pos b334,if_pos b335,if_neg b336,if_neg b337,if_neg b338,if_neg b339,if_pos b341,if_neg b343,if_neg b344,if_neg b346,if_neg b347,if_neg b348,if_neg b349,if_pos b350]
      rw [v351]
      have b352 : ¬ (i = ((3 * h) - 1)) := by clear b1 b29 b63 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333 b334 b335 b336 b337 b338 b339 b343 b344 b346 b347 b348 b350; omega
      have b353 : ¬ (i = (3 * h)) := by clear b1 b29 b63 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333 b334 b335 b336 b337 b338 b339 b341 b343 b344 b346 b347 b348 b349 b350 b352; omega
      have b354 : ¬ ((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b333 b334 b335 b336 b337 b338 b339 b341 b343 b344 b346 b347 b348 b349 b350 b352 b353; omega
      have b355 : ¬ (((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) = 0) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b333 b334 b335 b336 b337 b338 b339 b341 b343 b344 b346 b347 b348 b349 b350 b352 b353; omega
      have b356 : ¬ (((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) = 1) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b333 b334 b335 b336 b337 b338 b339 b341 b343 b344 b346 b347 b348 b349 b350 b352 b353 b354 b355; omega
      have b357 : (((((2 * (h - ((i + 1) / 3))) + 2) + ((2 * h) - 3)) - ((2 * h) + 1)) = 2) := by clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b333 b334 b335 b336 b337 b338 b339 b341 b343 b344 b346 b347 b348 b349 b350 b352 b353; omega
      have v358 : xp h i = (3 * h) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_pos b103,if_neg b104,if_neg b178,if_neg b263,if_neg b264,if_neg b265,if_neg b266,if_neg b299,if_neg b329,if_neg b330,if_pos b331,if_neg b333,if_pos b334,if_pos b335,if_neg b336,if_neg b337,if_neg b338,if_neg b339,if_pos b341,if_neg b343,if_neg b344,if_neg b346,if_neg b347,if_neg b348,if_neg b349,if_pos b350,if_neg b352,if_neg b353,if_neg b354,if_neg b355,if_neg b356,if_pos b357]
      rw [v358]
      all_goals (clear b1 b29 b63 b103 b104 b178 b263 b264 b265 b266 b299 b329 b330 b331 b333 b334 b335 b336 b337 b338 b339 b341 b343 b344 b346 b347 b348 b349 b350 b352 b353 b354 b355 b356 b357; omega)
end FamilyArith538
