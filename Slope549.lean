import Mathlib.Tactic
namespace Slope549

set_option maxHeartbeats 2000000
def D (s : ℚ) := s^2-2*s-2
def J (s f : ℚ) := (s-2)*f-2*(s-1)
def den (s t : ℚ) := D s*t-2*s
def num (s f t p : ℚ) := t*J s f-2*f-4*p
def Q (s f t p : ℚ) := num s f t p / den s t

theorem determinant (s f t p δ e : ℚ) :
    num s f (t-δ) (p+e) * den s t - num s f t p * den s (t-δ) =
      4 * δ * (f - D s*p - s*(s-1)) - 4*e*den s t := by
  unfold num den D J
  ring

theorem slope_gap (s f b C r : ℚ) (hs : 18≤s) (hf : 8*s^11≤f)
    (hb : 7≤b) (hbs : b≤s) (hC : 9≤C) (hCs : C≤2*s^2) (hr : 4≤r) (hrs : r≤s) :
    let D' := C-2/r
    let p₀ := b+3/2+5/(2*C)
    let t₀ := 2*b-1-1/C
    let p₁ := b+3/2+4/D'
    let t₁ := 2*b-1-1/D'
    Q s f t₀ p₀ + 1 ≤ Q s f t₁ p₁ := by
  dsimp only
  let W := C-2/r
  let δ := 2/(r*C*W)
  let k := (3/4)*r*C+5/2
  let e := k*δ
  let p := b+3/2+5/(2*C)
  let t := 2*b-1-1/C
  have h1 : 0<C := by linarith
  have hv : (2:ℚ)/r≤1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hW : 8≤W := by dsimp [W]; linarith
  have hWC : W≤C := by dsimp [W]; linarith [show 0≤(2:ℚ)/r by positivity]
  have hr0 : 0<r := by linarith
  have hW0 : 0<W := by linarith
  have hd : 0<δ := by dsimp [δ]; positivity
  have iu : 1/C≤1 := (div_le_one h1).mpr (by linarith)
  have iv : 1/W≤1 := (div_le_one hW0).mpr (by linarith)
  have ip : 5/(2*C)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have hwidth : r*C-r*W=2 := by
    dsimp [W]
    field_simp
    ring
  have eqt : t-δ = 2*b-1-1/W := by
    change (2*b-1-1/C)-2/(r*C*W) = 2*b-1-1/W
    field_simp [ne_of_gt hW0,ne_of_gt h1,ne_of_gt hr0]
    nlinarith only [hwidth]
  have tp : 2≤t-δ := by rw [eqt]; linarith
  have tt : t≤2*s := by dsimp [t]; linarith [show (0:ℚ)≤1/C by positivity]
  have pp : 0≤p ∧ p≤2*s := by dsimp [p]; constructor <;> linarith [show 0≤5/(2*C) by positivity]
  have hD : 3*s≤D s := by unfold D; nlinarith
  have d1 : 0 < den s (t-δ) := by
    unfold den
    nlinarith [mul_le_mul_of_nonneg_left tp (show 0≤D s by linarith)]
  have d0 : 0 < den s t := by
    unfold den
    nlinarith [mul_le_mul_of_nonneg_left (show 2≤t by linarith) (show 0≤D s by linarith)]
  have dmax : den s t≤2*s^3 := by
    unfold den
    have ht : 0≤t := by linarith
    have hh := mul_le_mul_of_nonneg_right (show D s≤s^2 by unfold D; nlinarith) ht
    have hh' := mul_le_mul_of_nonneg_left tt (sq_nonneg s)
    nlinarith
  have dmax' : den s (t-δ)≤2*s^3 := by
    unfold den at *
    nlinarith [mul_nonneg (show 0≤D s by linarith) hd.le]
  have hV : D s*p≤2*s^3 := by
    have hm := mul_le_mul_of_nonneg_right (show D s≤s^2 by unfold D; nlinarith) pp.1
    have hn := mul_le_mul_of_nonneg_left pp.2 (sq_nonneg s)
    nlinarith
  have hRC : r*C≤2*s^3 := by
    calc
      _ ≤ s*(2*s^2) := mul_le_mul hrs hCs h1.le (by linarith)
      _ = _ := by ring
  have hE : 0≤k ∧ k≤2*s^3 := by
    dsimp [k]
    have hrC := mul_nonneg hr0.le h1.le
    constructor <;> nlinarith [show (18:ℚ)^3≤s^3 by gcongr]
  have hEX : k*den s t≤4*s^6 := by
    calc
      _ ≤ (2*s^3)*(2*s^3) := mul_le_mul hE.2 dmax d0.le (by positivity)
      _ = _ := by ring
  have hCp : (r*C)*W≤4*s^5 := by
    calc
      _ ≤ (2*s^3)*(2*s^2) := mul_le_mul hRC (hWC.trans hCs) hW0.le (by positivity)
      _ = _ := by ring
  have hprod : (den s t * den s (t-δ))*((r*C)*W) ≤ 16*s^11 := by
    calc
      _ ≤ ((2*s^3)*(2*s^3))*(4*s^5) :=
        mul_le_mul (mul_le_mul dmax dmax' d1.le (by positivity)) hCp (by positivity) (by positivity)
      _ = _ := by ring
  have hpow : 16*s^6+8*s^3+4*s^2 ≤ 16*s^11 := by
    have h63 : s^3≤s^6 := by nlinarith [mul_nonneg (show 0≤s^3 by positivity) (show 0≤s^3-1 by nlinarith)]
    have h62 : s^2≤s^6 := by
      nlinarith [mul_nonneg (sq_nonneg s) (show 0≤s^4-1 by nlinarith [show (18:ℚ)^4≤s^4 by gcongr])]
    have h611 : 2*s^6≤s^11 := by
      nlinarith [mul_nonneg (show 0≤s^6 by positivity) (show 0≤s^5-2 by nlinarith [show (18:ℚ)^5≤s^5 by gcongr])]
    nlinarith
  have hbig : (den s t * den s (t-δ))*((r*C)*W) ≤
      2*(4*(f-D s*p-s*(s-1)) - 4*k*den s t) := by
    nlinarith [hV,hEX,hprod,hpow,hf]
  have hδ : (r*C)*W*δ=2 := by dsimp [δ]; field_simp
  have hh := mul_le_mul_of_nonneg_right hbig hd.le
  have hdet : den s t * den s (t-δ) ≤
      num s f (t-δ) (p+e)*den s t - num s f t p*den s (t-δ) := by
    rw [determinant]
    linear_combination (1/2:ℚ)*hh - (1/2:ℚ)*(den s t * den s (t-δ)) * hδ
  have eqp : p+e = b+3/2+4/W := by
    change (b+3/2+5/(2*C))+(3/4*r*C+5/2)*(2/(r*C*W)) = b+3/2+4/W
    field_simp [ne_of_gt hW0,ne_of_gt h1,ne_of_gt hr0]
    nlinarith only [hwidth]
  rw [←eqp,←eqt]
  change Q s f t p + 1 ≤ Q s f (t-δ) (p+e)
  unfold Q
  rw [show num s f t p / den s t + 1 = (num s f t p + den s t) / den s t by field_simp]
  apply (div_le_div_iff₀ d0 d1).mpr
  nlinarith
#print axioms slope_gap
end Slope549
