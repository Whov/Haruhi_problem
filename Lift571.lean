import Lift563
import Clip571
import Literal570

namespace SuperpermutationLowerBound.Refinement.Lift571
open Return562 Cuts562 ChainReturns LiteralHelpers560 LedgerHelpers560 Lift563
open Chart558
set_option maxHeartbeats 3000000

def _root_.SuperpermutationLowerBound.Refinement.Return562.Size.r571 (S : Size) :=
  Paired570.ls S.h * Paired570.ll S.h
def _root_.SuperpermutationLowerBound.Refinement.Return562.Size.c571 (S : Size) := 2*S.r571+1
def _root_.SuperpermutationLowerBound.Refinement.Return562.Size.b571 (S : Size) :=
  S.c571*S.b3-1
def _root_.SuperpermutationLowerBound.Refinement.Return562.Size.cap571 (S : Size) :=
  (2*S.d+4)*S.c571

theorem gap (S : Size) : S.e+1<S.d := by
  have hp : 3≤CycleArithmetic560.L S.h := by have := S.pos; unfold CycleArithmetic560.L;omega
  have h : 3*CycleArithmetic560.M S.h ≤ S.d := by
    unfold Size.d CycleArithmetic560.period
    exact Nat.mul_le_mul_right _ hp
  have hm : 3≤CycleArithmetic560.M S.h := by unfold CycleArithmetic560.M;omega
  change (S.d-1)/2+CycleArithmetic560.M S.h+1<S.d
  omega

theorem bareAlt (S : Size) (q : Nat) :
    Chart558.bare S.g (Saturation571.words (S.e-1) (S.d-2) 2 1 q) =
      repeatedCells (Literal570.pairedCells S false) q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [Saturation571.words,List.replicate_succ,List.flatten_cons] at *
    rw [bare_append,ih]
    rw [repeatedCells]
    simp only [bare_append,many,tile1,tile2,Literal570.pairedCells,Literal570.shortCells,
      Literal570.longCells,Literal570.cut,Bool.false_eq_true,ite_false,Bool.not_false,ite_true,
      List.append_assoc]

theorem localPrice (S : Size) {hk : 7≤S.x+8} {p : OverlapPath (S.x+8)}
    {hp : IsBlockAligned p} (seg : BlockAlignedLightSegment hk p hp)
    {ls : List ℕ} (real : RealizesChains (S.x+5) ls seg.deficitString)
    {trunk mid : List Chunk} {f l : Chunk}
    (flat : ((trunk++[f,l]).map Chunk.chains).flatten=ls)
    (hf : mid <:+: trunk) (cheap_all : ∀ c∈mid,cheap S.g c=true) :
    2*S.c571*mid.length≤S.b571*losses S.g mid+S.cap571 := by
  let w := mid.map (tag S)
  have hgood : ∀ t∈w,t≤2 := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    exact tag_bound S z (cheap_all z hz)
  have av : GapProof562.Avoid S.d S.e w := by
    refine ⟨?_,?_,?_⟩
    · intro hf'
      have q := hit_of_labels S seg real flat hf cheap_all _ hf'
      rw [many] at q
      exact actualE S seg q
    · intro hf'
      have q := hit_of_labels S seg real flat hf cheap_all _ hf'
      rw [bareX] at q
      exact actualX S seg q
    · intro hf'
      have q := hit_of_labels S seg real flat hf cheap_all _ hf'
      rw [bareY] at q
      exact actualY S seg q
  have nm : Density563.NoInteriorMax S.d w := by
    intro a b ha hb hit
    exact actualMax S seg a b ha hb (hit_of_labels S seg real flat hf cheap_all _ hit)
  have alt : ¬ Saturation571.words (S.e-1) (S.d-2) 2 1 S.r571 <:+: w := by
    intro h
    have f := hit_of_labels S seg real flat hf cheap_all _ h
    rw [bareAlt] at f
    exact Literal570.paired_exclusion S false seg f
  have hh := Clip571.localPrice S.d S.e S.r571 (gap S)
    (by have := S.e_ge;omega) w hgood av nm alt
  have hEq : GapProof562.score w=losses S.g mid := by
    unfold GapProof562.score losses w
    rw [List.map_map]
    congr 1
    apply List.map_eq_map_iff.mpr
    intro c hc
    have z := tag_bound S c (cheap_all c hc)
    rw [←price_eq S.g (by unfold Size.g;have := S.pos;omega) c (cheap_all c hc)]
    change (if tag S c=0 then 0 else 1) = _
    unfold Price558.loss
    have e : ¬ (label S.g c).val=3 := by dsimp [tag] at z; omega
    simp [tag,e]
  simpa only [show w.length=mid.length by simp [w],hEq,Size.cap571,Size.b571,Size.c571,Size.b3] using hh

#print axioms localPrice
end SuperpermutationLowerBound.Refinement.Lift571
