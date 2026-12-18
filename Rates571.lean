import Lift571
import Rates563
namespace SuperpermutationLowerBound.Refinement.Rates571
open Return562 Lift571 ChainReturns LedgerHelpers560
set_option maxHeartbeats 5000000

def mu := Rates563.mu
def slope (S : Size) : ℚ := (2*S.c571:ℕ)/(S.b571:ℚ)
def endp (S : Size) : ℚ := (S.cap571+4*S.c571:ℕ)/(S.b571:ℚ)
def T (S : Size) : ℚ := 2*mu S-slope S
def P (S : Size) : ℚ := T S/2+(S.g:ℚ)^2+endp S

theorem gb (S : Size) : 7≤S.g := Rates563.gb S
theorem basics (S : Size) :
    0<S.c571 ∧ 2*S.c571≤S.b571 ∧
    S.cap571+4*S.c571≤2*S.b571 ∧
    S.b571≤S.cap571+3*S.c571 := by
  have hd := S.d_ge
  have he : 7≤S.e := by
    change 7≤(S.d-1)/2+CycleArithmetic560.M S.h
    unfold CycleArithmetic560.M
    have := S.pos
    omega
  have ced := Lift571.gap S
  let c := S.c571
  have hc : 1≤c := by dsimp [c];unfold Size.c571;omega
  have lo := Nat.mul_le_mul_left c (show S.d+6≤S.b3 by unfold Size.b3;omega)
  have hi := Nat.mul_le_mul_left c (show S.b3≤S.d+S.d by unfold Size.b3;omega)
  change 0<c ∧ 2*c≤c*S.b3-1 ∧ (2*S.d+4)*c+4*c≤2*(c*S.b3-1) ∧
    c*S.b3-1≤(2*S.d+4)*c+3*c
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm S.d c]
  simp only [Nat.mul_add,Nat.mul_comm c 6] at lo hi
  omega

theorem bpos (S : Size) : (0:ℚ)<S.b571 := by
  obtain ⟨hc,hb,_,_⟩ := basics S
  exact_mod_cast (show 0<S.b571 by omega)

theorem sep_margin (S : Size) : S.cap571+2*S.c571≤2*S.b571 := by
  obtain ⟨_,_,h,_⟩ := basics S
  omega

theorem rate_bounds (S : Size) :
    0<slope S ∧ slope S≤1 ∧ 0≤endp S ∧ endp S≤2 := by
  obtain ⟨hc,hb,hcap,_⟩ := basics S
  have hbq := bpos S
  refine ⟨div_pos (by exact_mod_cast (show 0<2*S.c571 by omega)) hbq,
    (div_le_iff₀ hbq).2 ?_,div_nonneg (by positivity) hbq.le,
    (div_le_iff₀ hbq).2 ?_⟩
  · simpa using (show ((2*S.c571:Nat):ℚ)≤S.b571 by exact_mod_cast hb)
  · exact_mod_cast hcap

theorem period_le_P (S : Size) : ((onePeriod S.g:ℕ):ℚ) ≤ P S := by
  obtain ⟨_,_,_,hu⟩ := basics S
  have hcr : (S.b571:ℚ)≤((S.cap571+3*S.c571:ℕ):ℚ) := by exact_mod_cast hu
  have hreal : (1:ℚ)≤((S.cap571+3*S.c571:ℕ):ℚ)/(S.b571:ℚ) :=
    (le_div_iff₀ (bpos S)).2 (by simpa using hcr)
  rw [Rates563.mean_period]
  push_cast
  unfold P T slope endp mu Rates563.mu
  have eq : ((S.cap571+4*S.c571:ℕ):ℚ)/(S.b571:ℚ) -
      (((2*S.c571:ℕ):ℚ)/(S.b571:ℚ))/2 =
      ((S.cap571+3*S.c571:ℕ):ℚ)/(S.b571:ℚ) := by push_cast; ring
  nlinarith

theorem P_upperT (S : Size) : 0≤P S ∧ P S≤T S ∧ 6≤T S := by
  obtain ⟨h0,h1,h2,h3⟩ := rate_bounds S
  have hg : (7:ℚ)≤S.g := by exact_mod_cast gb S
  have hμ : mu S=(S.g:ℚ)^2+S.g-1 := by
    unfold mu Rates563.mu mean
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
    (price : 2*S.c571*m≤S.b571*d+S.cap571)
    (cnt : k≤2*m+4) (len : L+d≤mean S.g*k+S.g*S.g) :
    2*(L:ℚ)≤2*P S+T S*((k:ℚ)-1) := by
  have qb := bpos S
  have priceQ : 2*(S.c571:ℚ)*m≤(S.b571:ℚ)*d+S.cap571 := by exact_mod_cast price
  have cntQ : (k:ℚ)≤2*(m:ℚ)+4 := by exact_mod_cast cnt
  have lenQ : (L:ℚ)+d≤mu S*k+(S.g:ℚ)^2 := by
    unfold mu Rates563.mu
    rw [pow_two]
    exact_mod_cast len
  have hc : (0:ℚ)≤S.c571 := by positivity
  have gap : (k:ℚ)*S.c571≤(S.b571:ℚ)*d+((S.cap571+4*S.c571:ℕ):ℚ) := by
    have := mul_le_mul_of_nonneg_right cntQ hc
    push_cast
    nlinarith
  have hQ : (k:ℚ)*S.c571/(S.b571:ℚ)≤(d:ℚ)+endp S := by
    apply (div_le_iff₀ qb).2
    unfold endp
    rw [add_mul,div_mul_cancel₀ _ (ne_of_gt qb),mul_comm (d:ℚ)]
    exact gap
  calc
    _ ≤ 2*mu S*(k:ℚ)+2*(S.g:ℚ)^2-2*(d:ℚ) := by linarith
    _ ≤ 2*mu S*(k:ℚ)+2*(S.g:ℚ)^2+2*endp S-slope S*(k:ℚ) := by
      have e : slope S*(k:ℚ)=2*((k:ℚ)*S.c571/(S.b571:ℚ)) := by unfold slope;push_cast;ring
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
end SuperpermutationLowerBound.Refinement.Rates571
