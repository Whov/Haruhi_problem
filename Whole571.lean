import Rates571
import pairs.ActualOne
namespace SuperpermutationLowerBound.Refinement.Whole571
open Return562 Lift571 Rates571 ChainReturns LedgerHelpers560
set_option maxHeartbeats 6000000

theorem priced (S : Size) {hk : 7≤S.x+8} {p : OverlapPath (S.x+8)} {hp : IsBlockAligned p}
    (s : BlockAlignedLightSegment hk p hp)
    {ls : List ℕ} (real : RealizesChains (S.x+5) ls s.deficitString)
    {w : List Chunk} {f l : Chunk}
    (flat : ((w++[f,l]).map Chunk.chains).flatten=ls)
    (hi : ∀ c∈w,OneInterior S.g c)
    (hf : OneInterior S.g f) (hl : OneFinal S.g l) :
    2*(ls.sum:ℚ)≤2*P S+T S*((ls.length:ℚ)-1) := by
  have hg : 3≤S.g := by have := gb S; omega
  have pay := Stitch559.mapped_charge (cheap S.g) (loss S.g)
    (a:=2*S.c571) (b:=S.b571) (C:=S.cap571) (sep_margin S) w
    (fun x hx h => separator S.g hg x (hi x hx) h) (by
      intro left mid right he hcheap
      exact localPrice S s real flat ⟨left,right,he.symm⟩ hcheap)
  have hcnt := count w
  have hlenf := count_each f
  have hlenl := count_each l
  have isum := interior_sum S.g hg w hi
  have hfs := interior_len S.g hg f hf
  have hls := last_len S.g hg l hl
  have hsplit : ls=(w.map Chunk.chains).flatten++f.chains++l.chains := by
    rw [←flat]; simp [List.append_assoc]
  have hchains : ls.length≤2*w.length+4 := by
    rw [hsplit]; simp only [List.length_append];omega
  have hlen : ls.sum+losses S.g w≤mean S.g*ls.length+S.g*S.g := by
    rw [hsplit]
    simp only [List.sum_append,List.length_append,Nat.mul_add]
    omega
  exact affine S w.length (losses S.g w) ls.length ls.sum pay hchains hlen

theorem actual (S : Size) {hk : 7≤S.x+8} {p : OverlapPath (S.x+8)} {hp : IsBlockAligned p}
    (s : BlockAlignedLightSegment hk p hp) :
    ChainPacking (S.x+5) (P S) (T S) s.deficitString := by
  have hn : 7≤S.n := by unfold Size.n;omega
  have hg : 3≤S.g := by have := gb S;omega
  have avoid := actual_segment_returnAvoidance (n:=S.n) hn s
  have nsub : S.n-2=S.x+5 := by unfold Size.n;omega
  have hmod : S.n%3=1 := by rw [S.ng];omega
  have hdiv : S.n/3=S.g := by rw [S.ng];omega
  have loc : ResidueOneAvoidance (S.x+5) S.g s.deficitString := by
    simpa only [nsub,hdiv] using avoid.residueOne hmod
  have basic : BasicCellAvoidance (S.x+5) (onePeriod S.g) s.deficitString := by
    simpa only [nsub,show period S.n=onePeriod S.g by rw [S.ng]; exact period_onePeriod _]
      using avoid.basic
  intro gaps hgaps before after hd
  let ls := chainLengths (S.x+5) gaps
  have real : RealizesChains (S.x+5) ls s.deficitString := realizes_chainLengths (by omega) hgaps hd
  have pos : ∀ a∈ls,1≤a := chainLengths_positive _ _
  have ne : ls≠[] := chainLengthsFrom_nonempty _ 1 _
  have out : 2*(ls.sum:ℚ)≤2*P S+T S*((ls.length:ℚ)-1) := by
    by_cases hlen : 2≤ls.length
    · have hp' : 1≤onePeriod S.g := by have := S.u_ge;unfold Size.u at this;omega
      have hb := chain_bound_of_basic hp' real pos basic hlen
      have ss := oneSuccessors_of_avoidance real pos loc
      let chunks := greedyChunks S.g ls
      have cn : chunks≠[] := greedyChunks_ne_nil _ ne
      have valid := greedy_one_valid S.g ls hb ss
      have flat := greedyChunks_flatten S.g ls
      let l := chunks.getLast cn
      let trunk := chunks.dropLast
      have split : chunks=trunk++[l] := (List.dropLast_append_getLast cn).symm
      have hl : OneFinal S.g l := valid.last cn
      by_cases hz : trunk=[]
      · have hls : ls=l.chains := by
          rw [←flat]
          change (chunks.map Chunk.chains).flatten=_
          rw [split,hz]
          simp
        rw [hls]
        exact short_affine S l hl
      · let f := trunk.getLast hz
        let w := trunk.dropLast
        have hs : trunk=w++[f] := (List.dropLast_append_getLast hz).symm
        have full : chunks=w++[f,l] := by rw [split,hs]; simp [List.append_assoc]
        have flat' : ((w++[f,l]).map Chunk.chains).flatten=ls := full ▸ flat
        have hI : ∀ c∈w,OneInterior S.g c := by
          intro c hc
          apply valid.interior c
          change c∈trunk
          rw [hs]
          simp [hc]
        have hf : OneInterior S.g f := by
          apply valid.interior f
          change f∈trunk
          rw [hs]
          simp
        exact priced S s real flat' hI hf hl
    · have hlen1 : ls.length=1 := by have := List.length_pos_iff.mpr ne;omega
      obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hlen1
      have hb := chain_bound_of_pure real basic.pure a (by simp [ha])
      have hq : (a:ℚ)≤((onePeriod S.g : ℕ):ℚ) := by exact_mod_cast hb
      have he := period_le_P S
      rw [ha]
      simp
      linarith
  dsimp [ls] at out
  rw [chainLengths_sum,chainLengths_length] at out
  push_cast at out
  simp only [show S.x+5-2=S.x+3 by omega]
  linarith

#print axioms actual
end SuperpermutationLowerBound.Refinement.Whole571
