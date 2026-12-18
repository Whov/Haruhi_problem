import CollisionExamples
import PaidGroupActual
import DoublePayment552

namespace DoubleWitness552
open PaidMotif SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open GeneralAlt.CollisionFormula
open DoublePayment552
set_option maxRecDepth 180000
set_option maxHeartbeats 15000000

def shape (d : ℕ) : List ℕ := if d=13 then piece 9 7 else piece 9 6
def doublePattern : List ℕ := ((packet++packet).map shape).flatten
def doubleCells : List Bool := completedChains doublePattern

theorem hit : collision 8 doubleCells := by
  refine ⟨(⟨70,by decide⟩,10,2),(⟨771,by decide⟩,12,0),?_,?_,?_,?_⟩ <;> decide +kernel

theorem piece_of_length {R : ℕ} (hR : 1≤R) {xs : List (List ℕ)} {x : List ℕ}
    (hjoin : Joined 9 xs) (hlen : 2≤xs.length) (hx : x∈xs)
    (hl : x.length=2*R-1) (ha : Alternate 8 9 x ∨ Alternate 9 8 x) :
    x = piece 9 R := by
  rcases ha with ha | ha
  · exact alternate_unique ha (alternate_lengths 8 9 (R-1)) (hl.trans (piece_length 9 R hR).symm)
  · rcases joined_has_end hjoin hlen hx with hh | hh
    · cases x with
      | nil => simp at hh
      | cons a rest =>
        have ea : a=9 := ha.1
        simp [ea] at hh
    · have hodd : x.length%2=1 := by omega
      have e := last_of_alternate ha hh
      simp [hodd] at e

theorem no_double {ls d pre post : List ℕ} {xs : List (List ℕ)}
    (hreal : RealizesChains 13 ls d) (hcap : ¬ CellFactor 13 doubleCells d)
    (he : ls = pre ++ xs.flatten ++ post) (hp : post ≠ [])
    (hjoin : Joined 9 xs)
    (halt : ∀ x ∈ xs, Alternate 8 9 x ∨ Alternate 9 8 x) :
    NoDouble (xs.map List.length) := by
  intro left right heq
  have e : xs.map List.length = left ++ ((packet++packet) ++ right) := by
    simpa [List.append_assoc] using heq
  obtain ⟨preXs, rest, hs, hleft, hrest⟩ := List.map_eq_append_iff.mp e
  obtain ⟨mid, postXs, hrst, hmid, hright⟩ := List.map_eq_append_iff.mp hrest
  have hsplit : xs = preXs ++ mid ++ postXs := by simp [hs,hrst,List.append_assoc]
  have hmidlen : mid.length = 12 := by
    simpa [packet] using congrArg List.length hmid
  have hfull : 2≤xs.length := by simp only [hsplit,List.length_append]; omega
  have sh : ∀ x∈mid, shape x.length=x := by
    intro x hx
    have hl : x.length ∈ packet++packet :=
      hmid ▸ List.mem_map.mpr ⟨x,hx,rfl⟩
    have hx' : x∈xs := by simp [hsplit,hx]
    have hcase : x.length=13 ∨ x.length=11 := by simp [packet] at hl; omega
    rcases hcase with h13 | h11
    · simp only [shape,h13,ite_true]
      exact (piece_of_length (R:=7) (by decide) hjoin hfull hx' h13 (halt x hx')).symm
    · simp only [shape,h11,show (11:ℕ)≠13 by decide,ite_false]
      exact (piece_of_length (R:=6) (by decide) hjoin hfull hx' h11 (halt x hx')).symm
  have hm : (mid.map List.length).map shape = mid := by
    rw [List.map_map]
    calc
      _ = mid.map id := List.map_congr_left sh
      _ = mid := List.map_id _
  have hflat : mid.flatten = doublePattern := by
    rw [←hm,hmid]
    rfl
  have he' : ls=(pre++preXs.flatten) ++ doublePattern ++ (postXs.flatten++post) := by
    rw [he,hsplit,List.flatten_append,List.flatten_append,hflat]
    simp only [List.append_assoc]
  have hn : doublePattern≠[] := by decide
  have hfactor := completedChains_factor (pre++preXs.flatten) doublePattern (postXs.flatten++post)
    hn (by simp [hp])
  rw [←he'] at hfactor
  exact hcap (hreal _ hfactor)


#print axioms hit
#print axioms no_double
end DoubleWitness552
