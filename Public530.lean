import Word530
import Compare530
namespace Public530
set_option maxHeartbeats 1000000
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open SuperpermutationLowerBound.ChainReturns

theorem power (m : ℕ) (hm : 4≤m) :
    Word530.PairPower m (GeneralAlt.publicReturn m) := by
  intro hn
  rw [completedPair_normalization _ _ _ _ (by omega) (by omega)]
  have h := reversed_pair_return
    (cellRho (3*m) hn * (cellG (3*m) hn)^(2*m-1))
    (cellRho (3*m) hn * (cellG (3*m) hn)^(2*m-2))
    _ (by simpa only [mul_assoc] using alternating_pair_power m (by omega) hn)
  simpa only [mul_assoc] using h

theorem radius_bounds (m : ℕ) (hm : 6≤m) :
    4≤GeneralAlt.publicReturn m ∧ GeneralAlt.publicReturn m≤(3*m)^2 := by
  let s := 3*m
  have hs : 18≤s := by dsimp [s]; omega
  change 4≤SuperpermutationBounds.ChainReturns.returnZero s ∧
    SuperpermutationBounds.ChainReturns.returnZero s≤s^2
  unfold SuperpermutationBounds.ChainReturns.returnZero
  split_ifs with h
  · constructor
    · omega
    · have h1 : 2*s/7≤s := by omega
      exact h1.trans (by nlinarith)
  · obtain ⟨hu,hub,_⟩ := SuperpermutationBounds.ChainReturns.inverseSeven_spec (by omega : 2≤s) h
    let u := SuperpermutationBounds.ChainReturns.inverseSeven s
    have hu1 : 1≤u := hu
    have h2 : 1≤s-u := by dsimp [u]; omega
    change 4≤u*(s-u) ∧ u*(s-u)≤s^2
    constructor
    · by_cases hh : 4≤u
      · have hp := Nat.mul_le_mul hh h2; simpa using hp
      · have hp := Nat.mul_le_mul hu1 (show 4≤s-u by omega)
        simpa using hp
    · have hp := Nat.mul_le_mul (show u≤s by dsimp [u]; omega) (show s-u≤s by omega)
      simpa [pow_two] using hp

theorem word_general (m : ℕ) (hm : 6≤m)
    (w : Almanac.Word (3*m+1)) (hw : Almanac.IsSuperpermutation (3*m+1) w) :
    bound (3*m+1) (Word530.priceP (2*m-1) (GeneralAlt.publicReturn m))
       (Word530.priceT (2*m-1) (GeneralAlt.publicReturn m)) ≤ w.length :=
  Word530.actual_paid_word m _ (by omega) (radius_bounds m hm).1
    (GeneralAlt.public_both m (by omega)) (power m (by omega)) w hw
#print axioms word_general
end Public530
