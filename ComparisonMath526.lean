import Mathlib.Tactic
namespace ComparisonMath526

def D (s : ℚ) := s*(s-2)-2
def J (s f : ℚ) := (s-2)*f-2*(s-1)
def denom (s t : ℚ) := D s*t-2*s
def raw (s f p t : ℚ) := (J s f*t-2*f-4*p)/denom s t

theorem raw_delta (s f p t d : ℚ) (h₀ : denom s t≠0) (h₁ : denom s (t-d)≠0) :
  raw s f (p+1) (t-d)-raw s f p t =
    (d*(4*f-4*s*(s-1)-4*D s*p)-4*denom s t)/
      (denom s t*denom s (t-d)) := by
  unfold raw
  field_simp
  unfold denom J D
  ring

theorem factorial_scale (s : ℕ) (hs : 17≤s) :
    (2:ℚ)^s*((s:ℚ)^8/4+2*(s:ℚ)^4) ≤ s.factorial := by
  induction s, hs using Nat.le_induction with
  | base => decide +kernel
  | succ s hs ih =>
    have hs' : (17:ℚ)≤s := by exact_mod_cast hs
    have hp : (s:ℚ)+1≤(18/17)*(s:ℚ) := by linarith
    have e8 := pow_le_pow_left₀ (by positivity) hp 8
    have e4 := pow_le_pow_left₀ (by positivity) hp 4
    rw [mul_pow] at e8 e4
    have e8' := (mul_le_mul_of_nonneg_right (show (18/17:ℚ)^8≤2 by norm_num)
      (show 0≤(s:ℚ)^8 by positivity))
    have e4' := (mul_le_mul_of_nonneg_right (show (18/17:ℚ)^4≤2 by norm_num)
      (show 0≤(s:ℚ)^4 by positivity))
    have hc : ((s:ℚ)+1)^8/4+2*((s:ℚ)+1)^4 ≤
        2*((s:ℚ)^8/4+2*(s:ℚ)^4) := by linarith [e8.trans e8',e4.trans e4']
    have hm := mul_le_mul_of_nonneg_left hc (show 0≤(2:ℚ)^(s+1) by positivity)
    have hg := mul_le_mul_of_nonneg_right (show (4:ℚ)≤(s:ℚ)+1 by linarith)
      (show 0≤(s.factorial:ℚ) by positivity)
    have hi4 := mul_le_mul_of_nonneg_left ih (show (0:ℚ)≤4 by norm_num)
    rw [Nat.factorial_succ]
    push_cast
    rw [pow_succ] at hm ⊢
    nlinarith only [hm,hg,hi4]

set_option maxHeartbeats 1500000 in
theorem rounded_gain (n r : ℕ) (hn : 17≤n) (hr : r≤2^n) (p t : ℚ)
    (hp : 0≤p) (hp' : p≤(n:ℚ)^2/4) (ht : 10≤t) (ht' : t≤(n:ℚ)^2/2) :
    ⌈raw n n.factorial p t⌉₊+1 ≤
      ⌈raw n n.factorial (p+1) (t-1/(2*((r:ℚ)+2)))⌉₊ := by
  let s : ℚ := n
  let F : ℚ := n.factorial
  let q : ℚ := (2:ℚ)^n
  let d : ℚ := 1/(2*((r:ℚ)+2))
  have hs : 17≤s := by dsimp [s]; exact_mod_cast hn
  have hs0 : 0<s := by linarith
  have hq : 4≤q := by
    dsimp [q]
    exact (show (4:ℚ)=2^2 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) (show 2≤n by omega))
  have hrq : (r:ℚ)≤q := by dsimp [q]; exact_mod_cast hr
  have hdp : 0<d := by dsimp [d]; positivity
  have hdm : d≤1 := by
    dsimp [d]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [show (0:ℚ)≤r by positivity]
  have hdl : 1/(3*q)≤d := by
    dsimp [d]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hD1 : s≤D s := by unfold D; nlinarith only [hs]
  have hD2 : D s≤s^2 := by unfold D; nlinarith only [hs]
  have hD0 : 0<D s := hs0.trans_le hD1
  have hden (u : ℚ) (hu : 9≤u) (hu' : u≤s^2/2) :
      0<denom s u ∧ denom s u≤s^4/2 := by
    have q1 := mul_le_mul hD1 hu (by norm_num : (0:ℚ)≤9) hD0.le
    have q2 := mul_le_mul hD2 hu' (show 0≤u by linarith) (sq_nonneg s)
    unfold denom
    constructor <;> nlinarith only [q1,q2,hs]
  have h0 := hden t (by linarith) ht'
  have h1 := hden (t-d) (by linarith) (by linarith)
  have hnF : q*(s^8/4+2*s^4)≤F := factorial_scale n hn
  have hF4 : 2*s^4≤F := by
    have H := mul_le_mul_of_nonneg_right (show 1≤q by linarith) (show 0≤s^8/4+2*s^4 by positivity)
    linarith only [hnF,H,show 0≤s^8/4 by positivity]
  have hs4 : 4*s^2≤s^4 := by
    have H := mul_le_mul_of_nonneg_right (show 4≤s^2 by nlinarith) (sq_nonneg s)
    nlinarith only [H]
  have hnump : 3*F≤4*F-4*s*(s-1)-4*D s*p := by
    have H := mul_le_mul hD2 hp' hp (sq_nonneg s)
    nlinarith only [H,hs4,hF4,hs0]
  have hpF : 0≤F := by positivity
  have hM := mul_le_mul hdl hnump (show 0≤3*F by linarith) hdp.le
  have hcancel : (1/(3*q))*(3*F)=F/q := by
    field_simp <;> ring
  rw [hcancel] at hM
  have hFq : s^8/4+2*s^4≤F/q := (le_div_iff₀ (by linarith)).mpr (by simpa only [mul_comm] using hnF)
  have hnume : s^8/4 ≤ d*(4*F-4*s*(s-1)-4*D s*p)-4*denom s t := by linarith only [hFq,hM,h0.2]
  have hden2 := mul_le_mul h0.2 h1.2 h1.1.le (show 0≤s^4/2 by positivity)
  have hdiff : 1≤raw s F (p+1) (t-d)-raw s F p t := by
    rw [raw_delta _ _ _ _ _ h0.1.ne' h1.1.ne']
    apply (le_div_iff₀ (mul_pos h0.1 h1.1)).mpr
    nlinarith only [hnume,hden2]
  have hOld : 0≤raw s F p t := by
    apply div_nonneg _ h0.1.le
    have hst : s^2≤F := by
      have hEq := mul_le_mul_of_nonneg_left (show (1:ℚ)≤2*s^2 by nlinarith) (sq_nonneg s)
      nlinarith only [hEq,hF4]
    have hJ : 3*F≤J s F := by
      have hEq := mul_le_mul_of_nonneg_left hst (show 0≤s-5 by linarith)
      have H := mul_le_mul_of_nonneg_right (show (2:ℚ)≤s-5 by linarith) (sq_nonneg s)
      unfold J; nlinarith only [hEq,H,hs,sq_nonneg (s-1)]
    have he := mul_le_mul hJ ht (by norm_num : (0:ℚ)≤10) (show 0≤J s F by linarith)
    linarith only [he,hp',hst,hpF]
  change ⌈raw s F p t⌉₊+1≤⌈raw s F (p+1) (t-d)⌉₊
  rw [←Nat.ceil_add_one hOld]
  exact Nat.ceil_mono (by linarith)
#print axioms rounded_gain
#print axioms factorial_scale
#print axioms raw_delta
end ComparisonMath526
