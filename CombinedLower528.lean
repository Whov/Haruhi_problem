import TwoSidedEntry
import DirectedCompare526
import PaidUniform524
import Comparison520

namespace CombinedLower528
open SuperpermutationLowerBound

/-- The archived lower-bound function from Almanac #65. -/
noncomputable def previous (n : ℕ) : ℕ := GeneralThree.secondBound n

noncomputable def zero (m : ℕ) (hm : 4 ≤ m) : ℕ :=
  SuperpermutationLowerBound.ChainReturns.bound (3*m+2+1) (DirectedLedger526.newP m)
    (DirectedLedger526.newT m (DirectedWord526.capOrder m hm))

noncomputable def one (m : ℕ) : ℕ :=
  SuperpermutationLowerBound.ChainReturns.bound (3*m+1)
    (PaidMotif.priceP (2*m-1) (GeneralAlt.publicReturn m) 2)
    (PaidMotif.priceT (2*m-1) (GeneralAlt.publicReturn m) 2)

/-- The new three-branch lower-bound formula. Only arguments n ≥ 26 are claimed. -/
noncomputable def bound (n : ℕ) : ℕ :=
  if n % 3 = 0 then
    if h : 4 ≤ n/3-1 then zero (n/3-1) h else 0
  else if n % 3 = 1 then one (n/3)
  else Compare515.newer (n/3)

def Claim : Prop :=
  ∀ n : ℕ, 26 ≤ n → Almanac.LowerBoundAt n (bound n)

theorem previous_two (g : ℕ) (_hg : 6 ≤ g) :
    previous (3*g+2) = Public65520.archived g := by
  have hmod : (3*g+2)%3=2 := by omega
  have hdiv : (3*g+2)/3=g := by omega
  simp only [previous,GeneralThree.secondBound,hmod,ite_true,hdiv]
  unfold MixedStrips.TwoSided.mixedBound Public65520.archived
  rfl

theorem at_zero (m : ℕ) (hm : 4 ≤ m) : bound (3*m+2+1) = zero m hm := by
  simp only [bound,show (3*m+2+1)%3=0 by omega,ite_true,
    show (3*m+2+1)/3-1=m by omega,dite_eq_left hm]

theorem at_one (m : ℕ) : bound (3*m+1) = one m := by
  simp only [bound,show (3*m+1)%3=1 by omega,Nat.one_ne_zero,ite_false,ite_true,
    show (3*m+1)/3=m by omega]

theorem at_two (g : ℕ) : bound (3*g+2) = Compare515.newer g := by
  simp only [bound,show (3*g+2)%3=2 by omega,show (2:ℕ)≠0 by decide,
    show (2:ℕ)≠1 by decide,ite_false,show (3*g+2)/3=g by omega]

theorem checked : Claim := by
  intro n hn w hw
  by_cases h0 : n % 3 = 0
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 5 ≤ m ∧ n = 3*m+2+1 :=
      ⟨n/3-1, by omega, by omega⟩
    rw [at_zero m (by omega)]
    exact DirectedWord526.word_generic m (by omega) w hw
  by_cases h1 : n % 3 = 1
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 9 ≤ m ∧ n = 3*m+1 :=
      ⟨n/3, by omega, by omega⟩
    rw [at_one]
    exact PaidActual523.general_lower m (by omega) w hw
  · obtain ⟨g, hg, rfl⟩ : ∃ g : ℕ, 6 ≤ g ∧ n = 3*g+2 :=
      ⟨n/3, by omega, by omega⟩
    rw [at_two]
    apply General515.general_bound g hg
    intro p hlen hnd
    obtain ⟨u,v,he⟩ := hw p hnd hlen
    exact ⟨u,v,he.symm⟩

theorem strict (n : ℕ) (hn : 26 ≤ n) : previous n < bound n := by
  by_cases h0 : n % 3 = 0
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 5 ≤ m ∧ n = 3*m+2+1 :=
      ⟨n/3-1, by omega, by omega⟩
    rw [at_zero m (by omega)]
    simpa only [previous,GeneralThree.secondBound,GeneralThree.piecewiseBound,zero,
      show (3*m+2+1)%3=0 by omega, (show (0:ℕ) ≠ 2 by decide), ite_false, ite_true] using
      Nat.lt_of_succ_le (DirectedCompare526.generic_strict m hm)
  by_cases h1 : n % 3 = 1
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 9 ≤ m ∧ n = 3*m+1 :=
      ⟨n/3, by omega, by omega⟩
    rw [at_one]
    simpa only [previous,GeneralThree.secondBound,GeneralThree.piecewiseBound,one,
      show (3*m+1)%3=1 by omega, (show (1:ℕ) ≠ 2 by decide), Nat.one_ne_zero, ite_false, ite_true,
      show (3*m+1)/3=m by omega, dite_eq_left (show 4 ≤ m by omega)] using
      Nat.lt_of_succ_le (PaidUniform524.archived_strict m hm)
  · obtain ⟨g, hg, rfl⟩ : ∃ g : ℕ, 6 ≤ g ∧ n = 3*g+2 :=
      ⟨n/3, by omega, by omega⟩
    rw [previous_two g hg,at_two]
    exact Comparison520.strict_public g hg

#print axioms checked
#print axioms strict
end CombinedLower528
