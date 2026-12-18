import DirectedLedger526
import SourceThreshold547
namespace StrongGate547
open _root_.ChainReturns SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open DirectedPacking DirectedLedger526

def forbidden5 (m : ℕ) (ts : List PriceClass525.Tile) : Prop :=
   ∀ pre x y post, ts=pre++x::y::post →
    (PriceClass525.classify m y=.Z ∨ PriceClass525.classify m y=.B) →
      4<PriceClass525.score m x ∧ PriceClass525.potential (PriceClass525.classify m x)=0

theorem actual_forbidden5 (m : ℕ) (hm : 4≤m)
    {hk : 7 ≤ 3*m+2+1} {p : OverlapPath (3*m+2+1)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains (3*m+2-2) ls seg.deficitString)
    {cs tail : List Chunk} (hf : ((cs++tail).map Chunk.chains).flatten=ls)
    (hi : ∀ t∈cs, TwoInterior m t) :
    forbidden5 m (cs.map liftTile) := by
  intro pre x y post he ht
  have ea : cs.map liftTile=pre++([x,y]++post) := by simpa using he
  obtain ⟨u,v,hcs,hu,hv⟩ := List.map_eq_append_iff.mp ea
  obtain ⟨w,z,hv',hw,hz⟩ := List.map_eq_append_iff.mp hv
  have hw' : ∃ a b, w=[a,b] ∧ liftTile a=x ∧ liftTile b=y := by
    cases w with
    | nil => simp at hw
    | cons a as =>
      cases as with
      | nil => simp at hw
      | cons b bs =>
        have hh : liftTile a=x ∧ liftTile b=y ∧ bs=[] := by simpa using hw
        exact ⟨a,b,by simp [hh.2.2],hh.1,hh.2.1⟩
  obtain ⟨a,b,rfl,ha,hb⟩ := hw'
  subst x; subst y
  have hi' : TwoInterior m a := hi a (by simp [hcs,hv'])
  obtain ⟨preA,hA⟩ := end_eq a
  obtain ⟨lastB,hB,hB'⟩ := target_max m hm b ht
  have exclude (hA' : m+2≤PriceClass525.endChain (liftTile a)) : False := by
    apply actual_directed_chain_triple m (by omega) seg H hA' hB'
      (pre := (u.map Chunk.chains).flatten ++ preA)
      (post := ((z++tail).map Chunk.chains).flatten)
    rw [← hf,hcs,hv']
    simp [hA,hB,List.append_assoc]
  refine ⟨?_,?_⟩
  · by_contra! hb'
    have hQ : (m:ℤ)+6≤PriceClass525.Q m := by
      exact_mod_cast (PriceClass525.qlarge hm)
    have hQ' : 5≤2*((PriceClass525.Q m:ℤ)-m-4) := by
      have he : (PriceClass525.Q m:ℤ)=2*(m:ℤ)*((m:ℤ)+1) := by push_cast [PriceClass525.Q]; ring
      rw [he]
      have hm' : (4:ℤ)≤m := by exact_mod_cast hm
      nlinarith only [hm',mul_nonneg (show (0:ℤ)≤(m:ℤ)-4 by omega) (show (0:ℤ)≤m by positivity)]
    exact exclude (SourceThreshold547.cheap_ends_long (lift_interior m a hi') (by omega))
  · by_contra hb'
    exact exclude (source_long m hm a hi' (Or.inr hb'))

#print axioms actual_forbidden5
end StrongGate547
