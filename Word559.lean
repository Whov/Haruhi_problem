import Whole559
import bridge.GenericTransfer
import AlmanacDefs

namespace Word559
open SuperpermutationLowerBound.ChainReturns
open SuperpermutationLowerBound.Refinement.Whole559

theorem lower17 (w : Almanac.Word 17) (hw : Almanac.IsSuperpermutation 17 w) :
    377929702570998 ≤ w.length := by
  have h : bound 17 (22271/404) (11709/202) ≤ w.length := by
    apply word_bound_of_actualPacking (by decide)
    · constructor <;> norm_num
    · intro p hp s
      exact actual17 s
    · intro v hl hp
      obtain ⟨u,z,he⟩ := hw v hp hl
      exact ⟨u,z,he.symm⟩
  have he : bound 17 (22271/404) (11709/202) = 377929702570998 := by
    unfold bound lam intercept
    dsimp only
    rw [←Int.ceil_toNat,Rat.ceil_def']
    decide +kernel
  rwa [he] at h

theorem lower20 (w : Almanac.Word 20) (hw : Almanac.IsSuperpermutation 20 w) :
    2560989430180566447 ≤ w.length := by
  have h : bound 20 (11184/143) (11718/143) ≤ w.length := by
    apply word_bound_of_actualPacking (by decide)
    · constructor <;> norm_num
    · intro p hp s
      exact actual20 s
    · intro v hl hp
      obtain ⟨u,z,he⟩ := hw v hp hl
      exact ⟨u,z,he.symm⟩
  have he : bound 20 (11184/143) (11718/143) = 2560989430180566447 := by
    unfold bound lam intercept
    dsimp only
    rw [←Int.ceil_toNat,Rat.ceil_def']
    decide +kernel
  rwa [he] at h

/-- Two extra finite improvements to the residue-one general lower bound. -/
def Claim : Prop :=
  Almanac.LowerBoundAt 17 377929702570998 ∧ Almanac.LowerBoundAt 20 2560989430180566447

theorem checked : Claim := ⟨lower17,lower20⟩
#print axioms lower17
#print axioms lower20
#print axioms checked
end Word559
