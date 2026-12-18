import TightLedger547
namespace GateRank548
open PriceClass525 ZeroLedger525 LedgerFit525

def rank3 (a : ℕ) (n : Node) (s : ℤ) : ℤ :=
  match n with
  | .H => if 4<s then -1 else 0
  | .Z | .S => 0
  | .A i => (i:ℤ)+1
  | .C | .B => (a:ℤ)+1

theorem range {a : ℕ} {n : Node} {s : ℤ} (h : valid a n) :
    -1≤rank3 a n s ∧ rank3 a n s≤(a:ℤ)+1 := by
  cases n <;> simp [rank3,valid] at * <;> (try split) <;> omega

theorem discounted {a : ℕ} {n : Node} {s : ℤ} (h : valid a n) (hp : potential (tag n)=2) :
    rank3 a n s ≤ (a:ℤ) := by
  cases n <;> simp [rank3,valid,tag,potential] at * <;> omega

private theorem pot {n : Node} :
    potential (tag n)=0 ∨ potential (tag n)=2 := by cases n <;> simp [tag,potential]

theorem small_paid_target {a : ℕ} {x y : Node} {sx sy : ℤ}
    (hy : scoreFits (tag y) sy)
    (gate : (tag y=.Z ∨ tag y=.B) → 4<sx ∧ potential (tag x)=0)
    (h : rank3 a y sy≤0)
    (h0 : 0<sy+potential (tag y)-potential (tag x))
    (h1 : sy+potential (tag y)-potential (tag x)≤2) :
    potential (tag x)=2 := by
  have hx : potential (tag x)=0 ∨ potential (tag x)=2 := pot
  cases y
  · change 3≤sy at hy
    change sy+0-potential (tag x)≤2 at h1
    omega
  · have hgate := (gate (Or.inl rfl)).2
    change sy= -2 at hy
    change 0<sy+2-potential (tag x) at h0
    omega
  · simp [rank3] at h
    omega
  · change 1≤sy at hy
    change sy+2-potential (tag x)≤2 at h1
    omega
  · simp [rank3] at h
    omega
  · simp [rank3] at h
    omega

theorem negative_is_H {a : ℕ} {y : Node} {sy : ℤ} (h : rank3 a y sy<0) :
    y=.H ∧ 4<sy := by
  cases y <;> simp [rank3] at * <;> omega

theorem negative_target {a : ℕ} {x y : Node} {sy : ℤ}
    (h : rank3 a y sy<0) (h1 : sy+potential (tag y)-potential (tag x)≤3) :
    potential (tag x)=2 := by
  obtain ⟨rfl,hs⟩ := negative_is_H h
  have hx : potential (tag x)=0 ∨ potential (tag x)=2 := pot
  change sy+0-potential (tag x)≤3 at h1
  omega

theorem zero_progress {a : ℕ} {x y : Node} {sx sy : ℤ}
    (hx : valid a x) (hy : valid a y) (h : ZeroEdge x y)
    (gate : (tag y=.Z ∨ tag y=.B) → 4<sx ∧ potential (tag x)=0) :
    rank3 a x sx < rank3 a y sy := by
  cases h
  case hz =>
    have hh := (gate (Or.inl rfl)).1
    simp [rank3,hh]
  case hb =>
    have hh := (gate (Or.inr rfl)).1
    simp [rank3,hh]
  all_goals simp [rank3,valid] at * <;> omega

theorem weighted_step {a : ℕ} (ha : 1≤a) {x y : Node} {sx sy : ℤ} (q : ℤ) (hq : q=1 ∨ q=2)
    (hx : valid a x) (hy : valid a y) (hsy : scoreFits (tag y) sy)
    (gate : (tag y=.Z ∨ tag y=.B) → 4<sx ∧ potential (tag x)=0)
    (hz : sy+potential (tag y)-potential (tag x)=0 → ZeroEdge x y)
    (hc : 0≤sy+potential (tag y)-potential (tag x))
    (hp : 0<sy+potential (tag y)-potential (tag x) →
      q≤sy+potential (tag y)-potential (tag x)) :
    q*(1+rank3 a x sx) ≤ ((a:ℤ)+1)*(sy+potential (tag y)-potential (tag x))+q*rank3 a y sy := by
  let z := sy+potential (tag y)-potential (tag x)
  change q*(1+rank3 a x sx) ≤ ((a:ℤ)+1)*z+q*rank3 a y sy
  have h00 : 0≤z := hc
  have hq0 : 0≤q := by omega
  obtain ⟨hxlo,hxhi⟩ := range (s:=sx) hx
  obtain ⟨hylo,hyhi⟩ := range (s:=sy) hy
  by_cases e : z=0
  · have h := zero_progress (sx:=sx) (sy:=sy) hx hy (hz e) gate
    rw [e,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_left (by omega) hq0
  have hqz : q≤z := hp (by omega)
  have A : (1:ℤ)≤a := by exact_mod_cast ha
  by_cases h4 : 4≤z
  · have hs := mul_le_mul_of_nonneg_left h4 (show 0≤(a:ℤ)+1 by omega)
    rcases hq with rfl|rfl <;> linarith only [hs,hxhi,hylo,A]
  by_cases h3 : 3≤z
  · have hs := mul_le_mul_of_nonneg_left h3 (show 0≤(a:ℤ)+1 by omega)
    by_cases hY : 0≤rank3 a y sy
    · rcases hq with rfl|rfl <;> linarith only [hs,hxhi,hY,A]
    · have H := discounted (s:=sx) hx (negative_target (by omega : rank3 a y sy<0) (by omega : z≤3))
      rcases hq with rfl|rfl <;> linarith only [hs,H,hylo,A]
  by_cases hY : 1≤rank3 a y sy
  · have hs := mul_le_mul_of_nonneg_left hqz (show 0≤(a:ℤ)+1 by omega)
    rcases hq with rfl|rfl <;> linarith only [hs,hxhi,hY]
  · have H := discounted (s:=sx) hx (small_paid_target hsy gate (by omega : rank3 a y sy≤0)
      (by omega : 0<z) (by omega : z≤2))
    have hY' : 0≤rank3 a y sy := by
      by_contra! h
      obtain ⟨rfl,hh⟩ := negative_is_H h
      have hze : z=sy+0-potential (tag x) := rfl
      have hp' : potential (tag x)=0 ∨ potential (tag x)=2 := pot
      omega
    have hs := mul_le_mul_of_nonneg_left hqz (show 0≤(a:ℤ)+1 by omega)
    rcases hq with rfl|rfl <;> linarith only [hs,H,hY']
#print axioms weighted_step
end GateRank548
