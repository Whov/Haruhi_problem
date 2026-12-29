import RepeatPacking
import TwoSidedEntry

/-!
The third all-n lower bound. For n divisible by 3 the efficient pair is
charged for closing up after `returnTwo m` repetitions; other n are unchanged.
-/

namespace RepeatPacking
open _root_.ChainReturns SuperpermutationLowerBound.ChainReturns

/-- Number of repetitions after which the efficient pair closes up. -/
noncomputable def returnTwo (m : ℕ) : ℕ :=
  if hn : 7 ≤ 3*m+2 then orderOf (starMap m hn) else 1

/-- Price of any other step: 2, except 1 at m = 4 (n = 15). -/
def charge (m : ℕ) : ℕ := min 2 (m-3)

noncomputable def repeatBound (n : ℕ) : ℕ :=
  let m := n / 3 - 1
  bound n (priceP m) (priceT m (charge m) (returnTwo m))

theorem returnTwo_pos (m : ℕ) : 0 < returnTwo m := by
  unfold returnTwo
  split
  · exact orderOf_pos _
  · norm_num

theorem returnTwo_pow (m : ℕ) (hn : 7 ≤ 3*m+2) : starMap m hn ^ returnTwo m = 1 := by
  simp only [returnTwo, hn, ↓reduceDIte]
  exact pow_orderOf_eq_one _

theorem checked_repeat (n : ℕ) (hn : 15 ≤ n) (hmod : n % 3 = 0) (w : Almanac.Word n)
    (hw : Almanac.IsSuperpermutation n w) : repeatBound n ≤ w.length := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 4 ≤ m ∧ n = 3*m+2+1 := ⟨n/3-1, by omega, by omega⟩
  have hidx : (3*m+2+1)/3-1 = m := by omega
  have h := word_lower_repeat m (charge m) (returnTwo m) hm (by unfold charge; omega)
    (by unfold charge; omega) (by unfold charge; omega) (returnTwo_pos m)
    (returnTwo_pow m (by omega)) w hw
  simpa only [repeatBound, hidx] using h

/-! ### The new branch is strictly larger -/

theorem cube_le (x : ℕ) : x^3 ≤ 3^x := by
  by_cases h : x < 3
  · interval_cases x <;> norm_num
  · induction x, (not_lt.mp h) using Nat.le_induction with
    | base => norm_num
    | succ x hx ih =>
      have ih := ih (by omega)
      have h1 : 3*x^2 ≤ x^3 := by
        rw [pow_succ x 2, mul_comm]; exact Nat.mul_le_mul_left _ hx
      have h2 : 3*x ≤ x^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hx
      calc (x+1)^3 = x^3 + 3*x^2 + 3*x + 1 := by ring
        _ ≤ 3 * x^3 := by omega
        _ ≤ 3 * 3^x := Nat.mul_le_mul_left _ ih
        _ = 3^(x+1) := by rw [pow_succ]; ring

theorem prod_cube_le (s : Multiset ℕ) : s.prod^3 ≤ 3^s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.sum_cons, mul_pow, pow_add]
    exact Nat.mul_le_mul (cube_le a) ih

theorem returnTwo_le (m : ℕ) (hm : 4 ≤ m) : returnTwo m ≤ 3^(m+1) := by
  have hn : 7 ≤ 3*m+2 := by omega
  simp only [returnTwo, hn, ↓reduceDIte]
  set σ := starMap m hn
  have h1 : orderOf σ ≤ σ.cycleType.prod := by
    rw [← σ.lcm_cycleType]
    apply Nat.le_of_dvd
    · apply Nat.pos_of_ne_zero
      intro h0
      have := Equiv.Perm.two_le_of_mem_cycleType (Multiset.prod_eq_zero_iff.mp h0)
      omega
    · exact Multiset.lcm_dvd.mpr fun a ha => Multiset.dvd_prod ha
  have h2 : σ.cycleType.sum ≤ 3*(m+1) := by
    rw [σ.sum_cycleType]
    calc _ ≤ Fintype.card (Fin (3*m+2+1)) := Finset.card_le_univ _
      _ = 3*(m+1) := by rw [Fintype.card_fin]; ring
  have h3 := prod_cube_le σ.cycleType
  have h4 : (orderOf σ)^3 ≤ (3^(m+1))^3 := by
    calc _ ≤ σ.cycleType.prod^3 := Nat.pow_le_pow_left h1 3
      _ ≤ 3^σ.cycleType.sum := h3
      _ ≤ 3^(3*(m+1)) := Nat.pow_le_pow_right (by norm_num) h2
      _ = _ := by rw [← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h4

theorem growth (m : ℕ) (hm : 4 ≤ m) :
    3 * (3^(m+1) * (3*m+2)^8) ≤ 16 * (3*m+2).factorial := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h1 : (3*(m+1)+2)^8 ≤ 16 * (3*m+2)^8 := by
      have h := Nat.pow_le_pow_left (show 5*(3*(m+1)+2) ≤ 7*(3*m+2) by omega) 8
      rw [mul_pow, mul_pow] at h
      norm_num at h
      omega
    have hf : (3*(m+1)+2).factorial = (3*m+5)*((3*m+4)*((3*m+3)*(3*m+2).factorial)) := by
      rw [show 3*(m+1)+2 = 3*m+2+1+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
    have h2 : 48 * (3*m+2).factorial ≤ (3*(m+1)+2).factorial := by
      rw [hf]
      have ha : 48 ≤ (3*m+5)*((3*m+4)*(3*m+3)) :=
        calc 48 ≤ 17*(16*15) := by norm_num
          _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      calc _ ≤ ((3*m+5)*((3*m+4)*(3*m+3))) * (3*m+2).factorial := Nat.mul_le_mul_right _ ha
        _ = _ := by ring
    calc 3 * (3^(m+1+1) * (3*(m+1)+2)^8)
        ≤ 3 * (3^(m+1+1) * (16 * (3*m+2)^8)) := by gcongr
      _ = 48 * (3 * (3^(m+1) * (3*m+2)^8)) := by rw [pow_succ 3 (m+1)]; ring
      _ ≤ 48 * (16 * (3*m+2).factorial) := by gcongr
      _ ≤ _ := by linarith

/-- The two transfer fractions differ by at least one. -/
theorem fraction_step {n p₀ t₀ q F : ℚ} (hn : 14 ≤ n) (ht₀ : 2 ≤ t₀) (ht : t₀ ≤ n^2/2)
    (hp : 0 ≤ p₀ ∧ p₀ ≤ n^2/2) (hq : 0 < q ∧ q ≤ 1)
    (hF : n^8/4 ≤ 4*q*(F - n^4)) :
    let N (p t : ℚ) := ((n-2)*t-2)*F - (2*t*(n-1)+4*p)
    let D (t : ℚ) := n*((n-2)*t-2) - 2*t
    N p₀ t₀ / D t₀ + 1 ≤ N (p₀+2) (t₀-q) / D (t₀-q) := by
  intro N D
  have hc1 : 100 ≤ n*(n-2)-2 := by nlinarith
  have hc2 : n*(n-2)-2 ≤ n^2 - 28 := by nlinarith
  have hD (t : ℚ) : D t = (n*(n-2)-2)*t - 2*n := by dsimp [D]; ring
  have hlow (t : ℚ) (h : 1 ≤ t) : 0 < D t := by rw [hD]; nlinarith
  have h0 := hlow t₀ (by linarith)
  have h1 := hlow (t₀-q) (by linarith)
  have hup0 : D t₀ ≤ n^4/2 := by
    rw [hD]
    have := mul_le_mul hc2 ht (by linarith) (by nlinarith : (0:ℚ) ≤ n^2-28)
    nlinarith [sq_nonneg n]
  have hup1 : D (t₀-q) + 8 ≤ n^4/2 := by
    have hle : D (t₀-q) ≤ D t₀ := by
      rw [hD, hD]; nlinarith [mul_pos (show (0:ℚ) < n*(n-2)-2 by linarith) hq.1]
    have h2 : D t₀ + 8 ≤ n^4/2 := by
      rw [hD]
      have := mul_le_mul hc2 ht (by linarith) (by nlinarith : (0:ℚ) ≤ n^2-28)
      nlinarith [sq_nonneg n]
    linarith
  have hprod : D t₀ * (D (t₀-q) + 8) ≤ n^8/4 := by
    calc _ ≤ (n^4/2)*(n^4/2) := mul_le_mul hup0 hup1 (by linarith) (by positivity)
      _ = _ := by ring
  have hstuff : n*(n-1) + (n*(n-2)-2)*p₀ ≤ n^4 := by
    have h := mul_le_mul hc2 hp.2 hp.1 (by nlinarith : (0:ℚ) ≤ n^2-28)
    nlinarith [sq_nonneg n, mul_self_nonneg (n^2)]
  have hkey : N (p₀+2) (t₀-q) * D t₀ - N p₀ t₀ * D (t₀-q) =
      4*q*(F - (n*(n-1) + (n*(n-2)-2)*p₀)) - 8*D t₀ := by
    dsimp [N, D]; ring
  have hbig : 4*q*(F-n^4) ≤ 4*q*(F - (n*(n-1) + (n*(n-2)-2)*p₀)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [div_add_one (ne_of_gt h0), div_le_div_iff₀ h0 h1]
  nlinarith

theorem repeat_strict (n : ℕ) (hn : 15 ≤ n) (hmod : n % 3 = 0) :
    DirectedPacking.branchBound n + 1 ≤ repeatBound n := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 4 ≤ m ∧ n = 3*m+2+1 := ⟨n/3-1, by omega, by omega⟩
  have hidx : (3*m+2+1)/3-1 = m := by omega
  have hmQ : (4 : ℚ) ≤ m := by exact_mod_cast hm
  have hR0 := returnTwo_pos m
  have hR := returnTwo_le m hm
  have hRQ : (0 : ℚ) < returnTwo m := by exact_mod_cast hR0
  have hRQ' : (returnTwo m : ℚ) ≤ 3^(m+1) := by exact_mod_cast hR
  have hR1 : (1 : ℚ) ≤ returnTwo m := by exact_mod_cast hR0
  have hc1 : (1 : ℚ) ≤ charge m := by
    have : 1 ≤ charge m := by unfold charge; omega
    exact_mod_cast this
  have hc2 : (charge m : ℚ) ≤ 2 := by
    have : charge m ≤ 2 := by unfold charge; omega
    exact_mod_cast this
  have hmean : twoMean m = 2*(m:ℚ)^2 + 5/2*m - 1 := by
    have h := twoMean_threshold m (by omega)
    have hv : ((twoThreshold m : ℕ) : ℚ) = 2*(m:ℚ)*(m+1) := by simp [twoThreshold]
    rw [hv] at h
    linarith
  have hg : (3 : ℚ) * (3^(m+1) * (3*m+2)^8) ≤ 16 * ((3*m+2).factorial : ℚ) := by
    exact_mod_cast growth m hm
  set q : ℚ := (charge m : ℚ) / (2 * returnTwo m) with hq
  have hqpos : 0 < q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one (by positivity)]; linarith
  have hqlow : 1 ≤ 2*3^(m+1)*q := by
    rw [hq, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  have hF : ((3*m+2 : ℚ))^8/4 ≤ 4*q*(((3*m+2).factorial : ℚ) - (3*m+2)^4) := by
    set E : ℚ := (3*(m:ℚ)+2)^4 with hE
    have hE8 : (3*(m:ℚ)+2)^8 = E^2 := by rw [hE]; ring
    rw [hE8] at hg ⊢
    have hE1 : 100 ≤ E := by
      have h14 : (14:ℚ) ≤ 3*m+2 := by linarith
      calc (100:ℚ) ≤ 14^4 := by norm_num
        _ ≤ E := pow_le_pow_left₀ (by norm_num) h14 4
    have hT : (1:ℚ) ≤ 3^(m+1) := one_le_pow₀ (by norm_num)
    have hEE : 100*E ≤ 3^(m+1)*E^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hT (sq_nonneg E)]
    have h1 : 3^(m+1)*E^2/8 ≤ ((3*m+2).factorial : ℚ) - E := by linarith
    calc E^2/4 = 1*(E^2/4) := by ring
      _ ≤ (2*3^(m+1)*q)*(E^2/4) := mul_le_mul_of_nonneg_right hqlow (by positivity)
      _ = 4*q*(3^(m+1)*E^2/8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have key := fraction_step (n := 3*(m:ℚ)+2) (p₀ := DirectedPacking.priceP m)
    (t₀ := DirectedPacking.priceT m) (q := q) (F := ((3*m+2).factorial : ℚ))
    (by linarith)
    (by dsimp [DirectedPacking.priceT]; rw [hmean]; nlinarith)
    (by dsimp [DirectedPacking.priceT]; rw [hmean]; nlinarith)
    ⟨by dsimp [DirectedPacking.priceP]; rw [hmean]; nlinarith,
      by dsimp [DirectedPacking.priceP]; rw [hmean]; nlinarith⟩ ⟨hqpos, hq1⟩ hF
  have had := DirectedPacking.admissible_directed m hm
  have hpos : 0 ≤ (lam (3*m+2) (DirectedPacking.priceT m) * ((3*m+2).factorial : ℚ) -
      intercept (3*m+2) (DirectedPacking.priceP m) (DirectedPacking.priceT m)) /
      (((3*m+2 : ℕ) : ℚ) * lam (3*m+2) (DirectedPacking.priceT m) -
        2 * DirectedPacking.priceT m) := by
    rw [quotient_eq had]
    obtain ⟨_, _, hd1, _, hb⟩ := admissible_parameters had
    have hnf : ((3*m+2 : ℕ) : ℚ) ≤ ((3*m+2).factorial : ℚ) := by
      exact_mod_cast Nat.self_le_factorial _
    have h2 : (2 : ℚ) ≤ ((3*m+2 : ℕ) : ℚ) := by push_cast; linarith
    have h3 : (0 : ℚ) < delta (3*m+2) (DirectedPacking.priceT m) :=
      (admissible_parameters had).2.1
    exact div_nonneg (by linarith) (by linarith)
  have hP : priceP m = DirectedPacking.priceP m + 2 := by
    dsimp [priceP, DirectedPacking.priceP]; ring
  have hT : priceT m (charge m) (returnTwo m) = DirectedPacking.priceT m - q := by
    dsimp [priceT, DirectedPacking.priceT]
  simp only [DirectedPacking.branchBound, repeatBound, hidx, bound, Nat.add_sub_cancel]
  dsimp only at key
  simp only [lam, intercept] at hpos ⊢
  rw [hP, hT]
  push_cast at hpos ⊢
  have hceil := Nat.ceil_le_ceil key
  rw [Nat.ceil_add_one hpos] at hceil
  omega

end RepeatPacking

namespace GeneralThree

/-- The bound for every n: the third branch is new, the other two are b/65. -/
noncomputable def thirdBound (n : ℕ) : ℕ :=
  if n % 3 = 0 ∧ 15 ≤ n then RepeatPacking.repeatBound n else secondBound n

def ThirdGeneralLower : Prop :=
  ∀ n : ℕ, 13 ≤ n → ∀ w : Almanac.Word n,
    Almanac.IsSuperpermutation n w → thirdBound n ≤ w.length

theorem checked_third_lower : ThirdGeneralLower := by
  intro n hn w hw
  unfold thirdBound
  split_ifs with h
  · exact RepeatPacking.checked_repeat n h.2 h.1 w hw
  · exact checked_second_lower n hn w hw

theorem third_ge_second (n : ℕ) : secondBound n ≤ thirdBound n := by
  unfold thirdBound
  split_ifs with h
  · have := RepeatPacking.repeat_strict n h.2 h.1
    simp only [secondBound, piecewiseBound, h.1]
    norm_num
    omega
  · exact le_rfl

theorem third_gt_second (n : ℕ) (hn : 15 ≤ n) (h : n % 3 = 0) :
    secondBound n < thirdBound n := by
  have := RepeatPacking.repeat_strict n hn h
  simp only [thirdBound, h, hn, secondBound, piecewiseBound]
  norm_num
  omega

end GeneralThree
#print axioms GeneralThree.checked_third_lower
#print axioms GeneralThree.third_gt_second
