import Slope549
namespace Slope550
open Slope549
set_option maxHeartbeats 1500000

theorem gap (s f b C r : ℚ) (hs : 18≤s) (hf : 8*s^11≤f)
    (hb : 7≤b) (hbs : b≤s) (hC : 9≤C) (hCs : C≤2*s^2) (hr : 4≤r) (hrs : 3*r≤s) :
    let V := C-2/(3*r)
    let W := C-2/r
    Q s f (2*b-1-1/V) (b+3/2+4/V) + 1 ≤
      Q s f (2*b-1-1/W) (b+3/2+4/W) := by
  dsimp only
  let V := C-2/(3*r)
  let W := C-2/r
  let δ := 4/(3*r*V*W)
  let t := 2*b-1-1/V
  let p := b+3/2+4/V
  have hV : 8≤V := by
    dsimp [V]
    linarith [(div_le_one (show 0<3*r by positivity)).mpr (show 2≤3*r by linarith)]
  have hW : 8≤W := by
    dsimp [W]
    linarith [(div_le_one (show 0<r by positivity)).mpr (show 2≤r by linarith)]
  have hv : 0<V := by linarith
  have hw : 0<W := by linarith
  have hr0 : 0<r := by linarith
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hvw : 3*r*V-3*r*W=4 := by dsimp [V,W]; field_simp; ring
  have e : 1/W = 1/V+δ := by
    dsimp [δ]
    field_simp [ne_of_gt hv,ne_of_gt hw,ne_of_gt hr0]
    nlinarith only [hvw]
  change Q s f t p + 1 ≤ Q s f (2*b-1-1/W) (b+3/2+4/W)
  rw [show 2*b-1-1/W = t-δ by dsimp [t]; linarith,
      show b+3/2+4/W = p+4*δ by dsimp [p]; rw [div_eq_mul_one_div 4 W, div_eq_mul_one_div 4 V, e]; ring]
  change Q s f t p+1 ≤ Q s f (t-δ) (p+4*δ)
  have hD : 3*s≤D s := by unfold D; nlinarith
  have hDp : 0≤D s := by linarith
  have hDu : D s≤s^2 := by unfold D; linarith
  have h2t : 2≤t := by dsimp [t]; linarith [(div_le_one hv).mpr (show 1≤V by linarith)]
  have h2t' : 2≤t-δ := by
    have hi : 1/W≤1 := (div_le_one hw).mpr (by linarith)
    dsimp [t]
    linarith
  have htu : t≤2*s := by dsimp [t]; linarith [one_div_nonneg.mpr hv.le]
  have hpu : p≤2*s := by
    dsimp [p]
    linarith [(div_le_one hv).mpr (show 4≤V by linarith)]
  have hp0 : 0≤p := by dsimp [p]; linarith [show 0≤4/V by positivity]
  have denPos (u : ℚ) (hu : 2≤u) : 0<den s u := by
    unfold den
    nlinarith [mul_le_mul_of_nonneg_left hu hDp]
  have d0 := denPos t h2t
  have d1 := denPos (t-δ) h2t'
  have denUpper (u : ℚ) (hu : 2≤u) (hu' : u≤2*s) : den s u≤2*s^3 := by
    unfold den
    nlinarith [mul_le_mul_of_nonneg_right hDu (show 0≤u by linarith),
      mul_le_mul_of_nonneg_left hu' (sq_nonneg s)]
  have du := denUpper t h2t htu
  have dv := denUpper (t-δ) h2t' (by linarith)
  have hdp : D s*p≤2*s^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hDu hp0,
      mul_le_mul_of_nonneg_left hpu (sq_nonneg s)]
  have hVu : V≤2*s^2 := by dsimp [V]; linarith [show 0≤2/(3*r) by positivity]
  have hWu : W≤2*s^2 := by dsimp [W]; linarith [show 0≤2/r by positivity]
  let K := 3*r*V*W
  have hK : K ≤ 4*s^5 := by
    dsimp [K]
    calc
      _ ≤ (s*(2*s^2))*(2*s^2) :=
        mul_le_mul (mul_le_mul hrs hVu hv.le (by positivity)) hWu hw.le (by positivity)
      _ = _ := by ring
  have hKδ : K*δ=4 := by dsimp [K,δ]; field_simp
  have hprod : den s t * den s (t-δ) * K ≤ 16*s^11 := by
    calc
      _ ≤ ((2*s^3)*(2*s^3))*(4*s^5) :=
        mul_le_mul (mul_le_mul du dv d1.le (by positivity)) hK (by dsimp [K]; positivity) (by positivity)
      _ = _ := by ring
  have h3 : s^3≤s^11 := by gcongr <;> linarith
  have h2 : s^2≤s^3 := by gcongr <;> linarith
  have h18 : 18*s^3≤s^11 := by
    have ht : (18:ℚ)≤s^8 := le_trans hs (by simpa using (show s^1≤s^8 by gcongr <;> linarith))
    calc
      _ ≤ s^8*s^3 := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = _ := by ring
  have hbig : den s t * den s (t-δ) * K ≤
      4 * (4 * (f - D s*p-s*(s-1)) - 16*den s t) := by
    nlinarith only [hprod,h18,h2,hdp,du,hf,show 0≤s by linarith]
  have H := mul_le_mul_of_nonneg_right hbig hδ.le
  have H' : den s t * den s (t-δ) ≤
      num s f (t-δ) (p+4*δ)*den s t - num s f t p*den s (t-δ) := by
    rw [determinant]
    linear_combination (1/4:ℚ)*H - (1/4:ℚ)*(den s t * den s (t-δ))*hKδ
  unfold Q
  rw [show num s f t p / den s t + 1 = (num s f t p + den s t) / den s t by field_simp]
  apply (div_le_div_iff₀ d0 d1).mpr
  nlinarith
#print axioms gap
end Slope550
