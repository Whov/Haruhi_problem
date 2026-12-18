import Lift563

namespace SuperpermutationLowerBound.Refinement.Rates563
open Return562 Lift563 ChainReturns LedgerHelpers560
set_option maxHeartbeats 5000000

def mu (S : Size) : ℚ := (mean S.g : ℕ)
def slope (S : Size) : ℚ := 2/(S.b3 : ℚ)
def endp (S : Size) : ℚ := (S.cap3+4 : ℕ)/(S.b3 : ℚ)
def T (S : Size) : ℚ := 2*mu S-slope S
def P (S : Size) : ℚ := T S/2+(S.g : ℚ)^2+endp S

theorem gb (S : Size) : 7≤S.g := by unfold Size.g;have := S.pos;omega
theorem bpos (S : Size) : (0:ℚ)<S.b3 := by
  have h : 0<S.b3 := by unfold Size.b3; have := S.d_ge;omega
  exact_mod_cast h

theorem rate_bounds (S : Size) :
    0<slope S ∧ slope S≤1 ∧ 0≤endp S ∧ endp S≤2 := by
  have hQ := bpos S
  have hb : 2≤S.b3 := by unfold Size.b3;have := S.d_ge;omega
  have hc : S.cap3+4≤2*S.b3 := by unfold Size.cap3 Size.b3;have := S.e_ge;have := S.d_ge;omega
  refine ⟨div_pos (by norm_num) hQ, (div_le_iff₀ hQ).2 ?_, div_nonneg (by positivity) hQ.le,
    (div_le_iff₀ hQ).2 ?_⟩
  · simpa using (show (2:ℚ)≤S.b3 by exact_mod_cast hb)
  · exact_mod_cast hc

theorem mean_period (S : Size) : (onePeriod S.g : ℕ) = mean S.g+S.g*S.g+1 := by
  let g := S.g
  change onePeriod g=mean g+g*g+1
  have hg : 7≤g := gb S
  have hpos : 1≤g*g+g := by omega
  unfold onePeriod mean
  have e : g*(2*g+1)=g*g+g+(g*g) := by ring
  rw [e]
  omega

theorem period_le_P (S : Size) : ((onePeriod S.g : ℕ) : ℚ) ≤ P S := by
  have qb := bpos S
  have hc : S.b3≤S.cap3+3 := by
    have he := e_le_d S
    have hd := S.d_ge
    unfold Size.b3 Size.cap3
    omega
  have hcr : (S.b3 : ℚ) ≤ ((S.cap3+3 : ℕ) : ℚ) := by exact_mod_cast hc
  have hreal : (1 : ℚ) ≤ ((S.cap3+3 : ℕ) : ℚ)/(S.b3 : ℚ) := by
    exact (le_div_iff₀ qb).2 (by simpa using hcr)
  rw [mean_period]
  push_cast
  unfold P T slope endp mu
  have eq : ((S.cap3+4:ℕ):ℚ)/(S.b3:ℚ) - (2/(S.b3:ℚ))/2 =
      ((S.cap3+3:ℕ):ℚ)/(S.b3:ℚ) := by push_cast; ring
  nlinarith

theorem P_upperT (S : Size) : 0≤P S ∧ P S≤T S ∧ 6≤T S := by
  obtain ⟨h0,h1,h2,h3⟩ := rate_bounds S
  have hg : (7:ℚ)≤S.g := by exact_mod_cast gb S
  have hμ : mu S=(S.g:ℚ)^2+S.g-1 := by
    unfold mu mean
    rw [Nat.cast_sub (by have := gb S;omega : 1≤S.g*S.g+S.g)]
    push_cast
    ring
  have hgg : (0:ℚ)≤(S.g:ℚ)^2 := sq_nonneg _
  unfold P T
  rw [hμ]
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

theorem affine (S : Size) (m d k L : ℕ)
    (price : 2*m≤S.b3*d+S.cap3)
    (cnt : k≤2*m+4) (len : L+d≤mean S.g*k+S.g*S.g) :
    2*(L:ℚ)≤2*P S+T S*((k:ℚ)-1) := by
  have qb := bpos S
  have priceQ : 2*(m:ℚ)≤(S.b3:ℚ)*d+S.cap3 := by exact_mod_cast price
  have cntQ : (k:ℚ)≤2*(m:ℚ)+4 := by exact_mod_cast cnt
  have lenQ : (L:ℚ)+d≤mu S*k+(S.g:ℚ)^2 := by
    unfold mu
    rw [pow_two]
    exact_mod_cast len
  have gap : (k:ℚ)≤(S.b3:ℚ)*d+((S.cap3+4:ℕ):ℚ) := by push_cast; linarith
  have hQ : (k:ℚ)/(S.b3:ℚ)≤(d:ℚ)+endp S := by
    apply (div_le_iff₀ qb).2
    unfold endp
    rw [add_mul,div_mul_cancel₀ _ (ne_of_gt qb),mul_comm (d:ℚ)]
    exact gap
  calc
    _ ≤ 2*mu S*(k:ℚ)+2*(S.g:ℚ)^2-2*(d:ℚ) := by linarith
    _ ≤ 2*mu S*(k:ℚ)+2*(S.g:ℚ)^2+2*endp S-slope S*(k:ℚ) := by
      have e : slope S*(k:ℚ)=2*((k:ℚ)/(S.b3:ℚ)) := by unfold slope;ring
      rw [e]
      linarith
    _ = _ := by unfold P T;ring

theorem short_affine (S : Size) (c : Chunk) (hc : OneFinal S.g c) :
    2*(c.chains.sum:ℚ)≤2*P S+T S*((c.chains.length:ℚ)-1) := by
  have h := last_len S.g (by have := gb S;omega) c hc
  have k := count_each c
  apply affine S 0 0 _ _
  · simp
  · omega
  · simpa using h

#print axioms affine
end SuperpermutationLowerBound.Refinement.Rates563
