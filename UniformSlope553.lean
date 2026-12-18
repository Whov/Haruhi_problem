import Slope549
namespace UniformSlope553
open Slope549
set_option maxHeartbeats 1500000

theorem gap (s f b C r : ℚ) (hs : 18≤s) (hf : 8*s^11≤f)
    (hb : 7≤b) (hbs : b≤s) (hC : 9≤C) (hCs : C≤2*s^2) (hr : 4≤r) (hrs : r≤s) :
    let V := C-2/r
    let W := C-2/3
    Q s f (2*b-1-1/V) (b+3/2+4/V) + 1 ≤
      Q s f (2*b-1-1/W) (b+3/2+(25/6)/W) := by
  dsimp only
  let V := C-2/r
  let W := C-2/3
  let δ := 2*(r-3)/(3*r*V*W)
  let e := 4*δ+1/(6*W)
  let t := 2*b-1-1/V
  let p := b+3/2+4/V
  have hV : 8≤V := by
    dsimp [V]
    linarith [(div_le_one (show 0<r by linarith)).mpr (show 2≤r by linarith)]
  have hW : 8≤W := by
    dsimp [W]
    linarith
  have hv : 0<V := by linarith
  have hw : 0<W := by linarith
  have hr0 : 0<r := by linarith
  have hδ : 0<δ := by
    dsimp [δ]; exact div_pos (by linarith) (by positivity)
  have hvw : 3*r*V-3*r*W=2*(r-3) := by
    dsimp [V,W]; field_simp [hr0.ne'] <;> ring
  have eq : 1/W = 1/V+δ := by
    dsimp [δ]
    field_simp [ne_of_gt hv,ne_of_gt hw,ne_of_gt hr0]
    nlinarith only [hvw]
  have he : e≤(4+V)*δ := by
    have H : 1/(6*W) ≤ V*δ := by
      dsimp [δ]
      apply (div_le_iff₀ (show 0<6*W by positivity)).mpr
      rw [show V*(2*(r-3)/(3*r*V*W))*(6*W)=4*(r-3)/r by
        field_simp [hv.ne',hw.ne',hr0.ne'] <;> ring]
      apply (le_div_iff₀ hr0).mpr
      linarith
    dsimp [e]
    linarith
  change Q s f t p + 1 ≤ Q s f (2*b-1-1/W) (b+3/2+(25/6)/W)
  rw [show 2*b-1-1/W = t-δ by dsimp [t]; linarith,
      show b+3/2+(25/6)/W = p+e by
        dsimp [p,e]
        rw [show 1/(6*W)=(1/6)*(1/W) by field_simp [hw.ne'] <;> ring]
        rw [div_eq_mul_one_div (25/6) W, div_eq_mul_one_div 4 V, eq]
        ring]
  change Q s f t p+1 ≤ Q s f (t-δ) (p+e)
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
  have hVu : V≤2*s^2 := by dsimp [V]; linarith [show 0≤2/r by positivity]
  have hWu : W≤2*s^2 := by dsimp [W]; linarith
  let K := 3*r*V*W
  have hK : K ≤ 12*s^5 := by
    dsimp [K]
    calc
      _ ≤ ((3*s)*(2*s^2))*(2*s^2) :=
        mul_le_mul (mul_le_mul (by linarith : 3*r≤3*s) hVu hv.le (by positivity)) hWu hw.le (by positivity)
      _ = _ := by ring
  have hKδ : 2≤K*δ := by
    rw [show K*δ=2*(r-3) by dsimp [K,δ]; field_simp [hv.ne',hw.ne',hr0.ne'] <;> ring]
    linarith
  have hprod : den s t * den s (t-δ) * K ≤ 48*s^11 := by
    calc
      _ ≤ ((2*s^3)*(2*s^3))*(12*s^5) :=
        mul_le_mul (mul_le_mul du dv d1.le (by positivity)) hK (by dsimp [K]; positivity) (by positivity)
      _ = _ := by ring
  have h3 : s^3≤s^5 := by gcongr <;> linarith
  have h2 : s^2≤s^5 := by gcongr <;> linarith
  have h18 : 18*s^5≤s^11 := by
    have ht : (18:ℚ)≤s^6 := le_trans hs (by simpa using (show s^1≤s^6 by gcongr <;> linarith))
    calc
      _ ≤ s^6*s^5 := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = _ := by ring
  have hVd : (4+V)*den s t≤6*s^5 := by
    calc
      _ ≤ (3*s^2)*(2*s^3) :=
        mul_le_mul (by nlinarith : 4+V≤3*s^2) du d0.le (by positivity)
      _ = _ := by ring
  let L := f - D s*p-s*(s-1)-(4+V)*den s t
  have hL : 6*s^11≤L := by
    dsimp [L]
    nlinarith only [hf,hVd,h18,h3,h2,hdp,show 0≤s by linarith]
  have hL0 : 0≤L := le_trans (by positivity) hL
  have hbig : den s t * den s (t-δ) * K ≤ 8*L := by linarith
  have H := mul_le_mul_of_nonneg_right hbig hδ.le
  have H2 := mul_le_mul_of_nonneg_left hKδ (show 0≤den s t*den s (t-δ) by positivity)
  have H3 : den s t * den s (t-δ) ≤ 4*L*δ := by nlinarith only [H,H2]
  have hold := mul_le_mul_of_nonneg_right he (show 0≤den s t by positivity)
  have H' : den s t * den s (t-δ) ≤
      num s f (t-δ) (p+e)*den s t - num s f t p*den s (t-δ) := by
    rw [determinant]
    dsimp [L] at H3
    nlinarith only [H3,hold]
  unfold Q
  rw [show num s f t p / den s t + 1 = (num s f t p + den s t) / den s t by field_simp]
  apply (div_le_div_iff₀ d0 d1).mpr
  nlinarith
#print axioms gap
end UniformSlope553
