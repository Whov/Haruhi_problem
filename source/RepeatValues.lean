import RepeatEntry

/-! Return counts and the resulting values at the first three n in the branch. -/

namespace RepeatPacking
open _root_.ChainReturns SuperpermutationLowerBound.ChainReturns

theorem returnTwo_eq (m R : ℕ) (hm : 7 ≤ 3*m+2) (hR : 0 < R)
    (h1 : starMap m hm ^ R = 1)
    (h2 : ∀ p ∈ R.primeFactors, starMap m hm ^ (R/p) ≠ 1) : returnTwo m = R := by
  simp only [returnTwo, hm, ↓reduceDIte]
  exact orderOf_eq_of_pow_and_pow_div_prime hR h1
    fun p hp hd => h2 p (Nat.mem_primeFactors.mpr ⟨hp, hd, hR.ne'⟩)

theorem returnTwo_four : returnTwo 4 = 20 :=
  returnTwo_eq 4 20 (by norm_num) (by norm_num) (by decide +kernel) (by
    rw [show Nat.primeFactors 20 = {2,5} by decide +kernel]; decide +kernel)

theorem returnTwo_five : returnTwo 5 = 24 :=
  returnTwo_eq 5 24 (by norm_num) (by norm_num) (by decide +kernel) (by
    rw [show Nat.primeFactors 24 = {2,3} by decide +kernel]; decide +kernel)

theorem returnTwo_six : returnTwo 6 = 18 :=
  returnTwo_eq 6 18 (by norm_num) (by norm_num) (by decide +kernel) (by
    rw [show Nat.primeFactors 18 = {2,3} by decide +kernel]; decide +kernel)

theorem value_fifteen : repeatBound 15 = 1401154860965 := by
  norm_num [repeatBound, bound, returnTwo_four, charge, priceP, priceT, lam, intercept,
    twoMean, twoMax, twoThreshold, Nat.factorial]
  rw [(Nat.ceil_eq_iff (n := 6302201753) (by norm_num)).2 (by constructor <;> norm_num)]

theorem value_eighteen : repeatBound 18 = 6779149503715131 := by
  norm_num [repeatBound, bound, returnTwo_five, charge, priceP, priceT, lam, intercept,
    twoMean, twoMax, twoThreshold, Nat.factorial]
  rw [(Nat.ceil_eq_iff (n := 21088369891116) (by norm_num)).2 (by constructor <;> norm_num)]

theorem value_twentyone : repeatBound 21 = 53646169306336625348 := by
  norm_num [repeatBound, bound, returnTwo_six, charge, priceP, priceT, lam, intercept,
    twoMean, twoMax, twoThreshold, Nat.factorial]
  rw [(Nat.ceil_eq_iff (n := 122325126450545330) (by norm_num)).2 (by constructor <;> norm_num)]

theorem old_fifteen : DirectedPacking.branchBound 15 = 1401154860916 := by
  norm_num [DirectedPacking.branchBound, bound, DirectedPacking.priceP,
    DirectedPacking.priceT, lam, intercept, twoMean, twoMax, twoThreshold, Nat.factorial]
  rw [(Nat.ceil_eq_iff (n := 6302201704) (by norm_num)).2 (by constructor <;> norm_num)]

/-- S(15) is at least 1,401,154,860,965, which is 49 more than b/65 gives. -/
theorem word_fifteen (w : Almanac.Word 15) (hw : Almanac.IsSuperpermutation 15 w) :
    1401154860965 ≤ w.length := by
  have h := checked_repeat 15 (by norm_num) (by norm_num) w hw
  rwa [value_fifteen] at h

end RepeatPacking
#print axioms RepeatPacking.value_fifteen
#print axioms RepeatPacking.value_eighteen
#print axioms RepeatPacking.value_twentyone
#print axioms RepeatPacking.old_fifteen
