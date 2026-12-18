import ArithDefs536
namespace Arith536
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part5 (h i : ℕ) (hh : 3≤h) (hi : i≤6*h) (b1 : ¬ (i = 0)) (b23 : ¬ (i = 1)) (b67 : ¬ (i = 2)) (b125 : (i < ((6 * h) - 6))) (b126 : ¬ ((i % 3) = 0)) (b247 : ((i % 3) = 1)) :
    lpos h (posz h (negrot h (negz h (lneg h (e h i))))) = e h (xpow h i) := by
  have v248 : e h i = (i + 6) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247]
  rw [v248]
  have b249 : (((i + 6) % 3) = 1) := by clear b1 b23 b67 b125 b126; omega
  have b250 : ¬ ((i + 6) = 1) := by clear b1 b23 b67 b125 b126 b247 b249; omega
  by_cases b251 : ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) < (2 * h))
  · skip
    have b252 : ¬ ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) = 0) := by clear b1 b23 b67 b126 b247 b249 b250 b251; omega
    have v253 : lneg h (i + 6) = ((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_pos b251,if_neg b252]
    rw [v253]
    have b254 : ¬ (((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) = (6 * h)) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b251 b252; omega
    have b255 : ((((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) + ((3 * h) + 3)) < (6 * h)) := by clear b1 b23 b67 b126 b247 b249 b250 b252 b254; omega
    have v256 : negz h ((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) = (((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) + ((3 * h) + 3)) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_pos b251,if_neg b252,if_neg b254,if_pos b255]
    rw [v256]
    have b257 : ¬ ((((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) + ((3 * h) + 3)) < 2) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b252 b254 b255; omega
    have v258 : negrot h (((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) + ((3 * h) + 3)) = ((((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_pos b251,if_neg b252,if_neg b254,if_pos b255,if_neg b257]
    rw [v258]
    have b259 : ¬ (((((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) = (6 * h)) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b251 b252 b254; omega
    have b260 : ¬ ((((((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) < (6 * h)) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b252 b254 b255 b259; omega
    have v261 : posz h ((((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) = ((((((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_pos b251,if_neg b252,if_neg b254,if_pos b255,if_neg b257,if_neg b259,if_neg b260]
    rw [v261]
    have b262 : ((((((((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) % 3) = 1) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b252 b254 b255 b259; omega
    have b263 : ¬ (((((((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) = 1) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b252 b254 b255 b259 b260 b262; omega
    have b264 : ¬ ((((2 * h) - ((((((((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) - 1) / 3)) + (h - 2)) < (2 * h)) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b252 b254 b259 b262 b263; omega
    have b265 : ¬ (((((2 * h) - ((((((((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) - 1) / 3)) + (h - 2)) - (2 * h)) = 0) := by clear b1 b23 b67 b126 b247 b249 b250 b252 b254 b259 b262 b263; omega
    have v266 : lpos h ((((((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) = ((3 * ((2 * h) - ((((2 * h) - ((((((((3 * ((2 * h) - (((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)))) + 1) + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) - 1) / 3)) + (h - 2)) - (2 * h)))) + 1) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_pos b251,if_neg b252,if_neg b254,if_pos b255,if_neg b257,if_neg b259,if_neg b260,if_pos b262,if_neg b263,if_neg b264,if_neg b265]
    rw [v266]
    have v267 : xpow h i = i := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_pos b251,if_neg b252,if_neg b254,if_pos b255,if_neg b257,if_neg b259,if_neg b260,if_pos b262,if_neg b263,if_neg b264,if_neg b265]
    rw [v267]
    have v268 : e h i = (i + 6) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_pos b251,if_neg b252,if_neg b254,if_pos b255,if_neg b257,if_neg b259,if_neg b260,if_pos b262,if_neg b263,if_neg b264,if_neg b265]
    rw [v268]
    all_goals (clear b1 b23 b67 b249 b250 b252 b254 b259 b262 b263; omega)
  · skip
    by_cases b269 : (((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)) = 0)
    · skip
      have v270 : lneg h (i + 6) = 1 := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_neg b251,if_pos b269]
      rw [v270]
      have b271 : ¬ (1 = (6 * h)) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b251 b269; omega
      have b272 : ((1 + ((3 * h) + 3)) < (6 * h)) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b251 b269 b271; omega
      have v273 : negz h 1 = (1 + ((3 * h) + 3)) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_neg b251,if_pos b269,if_neg b271,if_pos b272]
      rw [v273]
      have b274 : ¬ ((1 + ((3 * h) + 3)) < 2) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b251 b269 b271 b272; omega
      have v275 : negrot h (1 + ((3 * h) + 3)) = ((1 + ((3 * h) + 3)) - 2) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_neg b251,if_pos b269,if_neg b271,if_pos b272,if_neg b274]
      rw [v275]
      have b276 : ¬ (((1 + ((3 * h) + 3)) - 2) = (6 * h)) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b251 b269 b271 b272 b274; omega
      have b277 : ¬ ((((1 + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) < (6 * h)) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b251 b269 b271 b272 b274 b276; omega
      have v278 : posz h ((1 + ((3 * h) + 3)) - 2) = ((((1 + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_neg b251,if_pos b269,if_neg b271,if_pos b272,if_neg b274,if_neg b276,if_neg b277]
      rw [v278]
      have b279 : ((((((1 + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) % 3) = 1) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b251 b269 b271 b272 b274 b276; omega
      have b280 : (((((1 + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) = 1) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b251 b269 b271 b272 b274 b276 b279; omega
      have b281 : ((0 + (h - 2)) < (2 * h)) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b251 b269 b271 b272 b274 b276 b277 b279 b280; omega
      have b282 : ¬ ((0 + (h - 2)) = 0) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b251 b269 b271 b272 b274 b276 b277 b279 b280 b281; omega
      have v283 : lpos h ((((1 + ((3 * h) + 3)) - 2) + ((3 * h) - 1)) - (6 * h)) = ((3 * ((2 * h) - (0 + (h - 2)))) + 1) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_neg b251,if_pos b269,if_neg b271,if_pos b272,if_neg b274,if_neg b276,if_neg b277,if_pos b279,if_pos b280,if_pos b281,if_neg b282]
      rw [v283]
      have v284 : xpow h i = i := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_neg b251,if_pos b269,if_neg b271,if_pos b272,if_neg b274,if_neg b276,if_neg b277,if_pos b279,if_pos b280,if_pos b281,if_neg b282]
      rw [v284]
      have v285 : e h i = (i + 6) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_neg b251,if_pos b269,if_neg b271,if_pos b272,if_neg b274,if_neg b276,if_neg b277,if_pos b279,if_pos b280,if_pos b281,if_neg b282]
      rw [v285]
      all_goals (clear b1 b23 b67 b249 b250 b271 b272 b274 b276 b277 b279 b280 b282; omega)
    · skip
      have v286 : lneg h (i + 6) = ((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_neg b251,if_neg b269]
      rw [v286]
      have b287 : ¬ (((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) = (6 * h)) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b251 b269; omega
      have b288 : ¬ ((((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) < (6 * h)) := by clear b126 b247 b249 b250 b269 b287; omega
      have v289 : negz h ((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) = ((((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_neg b251,if_neg b269,if_neg b287,if_neg b288]
      rw [v289]
      have b290 : ¬ (((((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) < 2) := by clear b126 b247 b249 b250 b269 b287; omega
      have v291 : negrot h ((((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) = (((((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_neg b251,if_neg b269,if_neg b287,if_neg b288,if_neg b290]
      rw [v291]
      have b292 : ¬ ((((((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) = (6 * h)) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b287; omega
      have b293 : (((((((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) < (6 * h)) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b287 b292; omega
      have v294 : posz h (((((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) = ((((((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_neg b251,if_neg b269,if_neg b287,if_neg b288,if_neg b290,if_neg b292,if_pos b293]
      rw [v294]
      have b295 : ((((((((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) % 3) = 1) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b269 b287 b292 b293; omega
      have b296 : ¬ (((((((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) = 1) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b251 b269 b287 b292 b293 b295; omega
      have b297 : ((((2 * h) - ((((((((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) - 1) / 3)) + (h - 2)) < (2 * h)) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b251 b269 b287 b292 b295 b296; omega
      have b298 : ¬ ((((2 * h) - ((((((((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) - 1) / 3)) + (h - 2)) = 0) := by clear b1 b23 b67 b125 b126 b247 b249 b250 b251 b269 b287 b292 b295 b296 b297; omega
      have v299 : lpos h ((((((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) = ((3 * ((2 * h) - (((2 * h) - ((((((((3 * ((2 * h) - ((((2 * h) - (((i + 6) - 1) / 3)) + (h + 2)) - (2 * h)))) + 1) + ((3 * h) + 3)) - (6 * h)) - 2) + ((3 * h) - 1)) - 1) / 3)) + (h - 2)))) + 1) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_neg b251,if_neg b269,if_neg b287,if_neg b288,if_neg b290,if_neg b292,if_pos b293,if_pos b295,if_neg b296,if_pos b297,if_neg b298]
      rw [v299]
      have v300 : xpow h i = i := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_neg b251,if_neg b269,if_neg b287,if_neg b288,if_neg b290,if_neg b292,if_pos b293,if_pos b295,if_neg b296,if_pos b297,if_neg b298]
      rw [v300]
      have v301 : e h i = (i + 6) := by simp only [ite_true,ite_false,e,sm,lg,sc,lc,wr,lpos,lneg,posz,negz,negrot,xbig,xbcode,xpow,if_neg b1,if_neg b23,if_neg b67,if_pos b125,if_neg b126,if_pos b247,if_pos b249,if_neg b250,if_neg b251,if_neg b269,if_neg b287,if_neg b288,if_neg b290,if_neg b292,if_pos b293,if_pos b295,if_neg b296,if_pos b297,if_neg b298]
      rw [v301]
      all_goals (clear b249 b250 b269 b287 b292 b295 b296 b298; omega)
end Arith536
