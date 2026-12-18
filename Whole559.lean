import ActualLedger559
import pairs.ActualOne

namespace SuperpermutationLowerBound.Refinement.Whole559
open ChainReturns
set_option maxHeartbeats 3000000

theorem actual17 {hk : 7 ≤ 17} {p : OverlapPath 17} {hp : IsBlockAligned p}
    (s : BlockAlignedLightSegment hk p hp) :
    ChainPacking 14 (22271/404) (11709/202) s.deficitString := by
  have avoid := actual_segment_returnAvoidance (n:=16) (by decide) s
  have loc : ResidueOneAvoidance 14 5 s.deficitString := avoid.residueOne (by decide)
  have basic : BasicCellAvoidance 14 (onePeriod 5) s.deficitString := by
    simpa only [show period 16 = onePeriod 5 by decide] using avoid.basic
  intro gaps hg before after hd
  let ls := chainLengths 14 gaps
  have real : RealizesChains 14 ls s.deficitString := realizes_chainLengths (by decide) hg hd
  have pos : ∀ x ∈ ls, 1 ≤ x := chainLengths_positive 14 gaps
  have ne : ls ≠ [] := chainLengthsFrom_nonempty 14 1 gaps
  have out : 2*(ls.sum : ℚ) ≤ (22271/202 : ℚ)+(11709/202)*((ls.length : ℚ)-1) := by
    by_cases hlen : 2 ≤ ls.length
    · have hb := chain_bound_of_basic (by decide : 1 ≤ onePeriod 5) real pos basic hlen
      have succ := oneSuccessors_of_avoidance real pos loc
      let chunks := greedyChunks 5 ls
      have cn : chunks ≠ [] := greedyChunks_ne_nil 5 ne
      have valid := greedy_one_valid 5 ls hb succ
      have flat := greedyChunks_flatten 5 ls
      let l := chunks.getLast cn
      let trunk := chunks.dropLast
      have split : chunks = trunk ++ [l] := (List.dropLast_append_getLast cn).symm
      have hl : OneFinal 5 l := valid.last cn
      by_cases hz : trunk = []
      · have hls : ls = l.chains := by
          rw [←flat]
          change (chunks.map Chunk.chains).flatten = _
          rw [split,hz]
          simp
        have hL := ActualLedger559.last_len 5 (by decide) l hl
        have hC := ActualLedger559.count_each l
        norm_num [ActualLedger559.mean] at hL
        have hlo : (l.chains.sum : ℚ) ≤ 29*(l.chains.length : ℚ)+25 := by exact_mod_cast hL
        have hco : (l.chains.length : ℚ) ≤ 2 := by exact_mod_cast hC
        rw [hls]
        linarith
      · let f := trunk.getLast hz
        let w := trunk.dropLast
        have hs : trunk = w ++ [f] := (List.dropLast_append_getLast hz).symm
        have full : chunks = w ++ [f,l] := by rw [split,hs]; simp [List.append_assoc]
        have flat' : ((w++[f,l]).map Chunk.chains).flatten = ls := full ▸ flat
        have hi : ∀ c ∈ w, OneInterior 5 c := by
          intro c hc
          apply valid.interior c
          change c ∈ trunk
          rw [hs]; simp [hc]
        have hf : OneInterior 5 f := by
          apply valid.interior f
          change f ∈ trunk
          rw [hs]; simp
        exact ActualLedger559.priced17 s real flat' hi hf hl
    · have hlen1 : ls.length = 1 := by have := List.length_pos_iff.mpr ne; omega
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hlen1
      have hb := chain_bound_of_pure real basic.pure x (by simp [hx])
      have hq : (x : ℚ) ≤ (onePeriod 5 : ℕ) := by exact_mod_cast hb
      rw [hx]
      change (x : ℚ) ≤ (55 : ℚ) at hq
      norm_num
      linarith
  dsimp [ls] at out
  rw [chainLengths_sum,chainLengths_length] at out
  push_cast at out
  linarith

theorem actual20 {hk : 7 ≤ 20} {p : OverlapPath 20} {hp : IsBlockAligned p}
    (s : BlockAlignedLightSegment hk p hp) :
    ChainPacking 17 (11184/143) (11718/143) s.deficitString := by
  have avoid := actual_segment_returnAvoidance (n:=19) (by decide) s
  have loc : ResidueOneAvoidance 17 6 s.deficitString := avoid.residueOne (by decide)
  have basic : BasicCellAvoidance 17 (onePeriod 6) s.deficitString := by
    simpa only [show period 19 = onePeriod 6 by decide] using avoid.basic
  intro gaps hg before after hd
  let ls := chainLengths 17 gaps
  have real : RealizesChains 17 ls s.deficitString := realizes_chainLengths (by decide) hg hd
  have pos : ∀ x ∈ ls, 1 ≤ x := chainLengths_positive 17 gaps
  have ne : ls ≠ [] := chainLengthsFrom_nonempty 17 1 gaps
  have out : 2*(ls.sum : ℚ) ≤ (22368/143 : ℚ)+(11718/143)*((ls.length : ℚ)-1) := by
    by_cases hlen : 2 ≤ ls.length
    · have hb := chain_bound_of_basic (by decide : 1 ≤ onePeriod 6) real pos basic hlen
      have succ := oneSuccessors_of_avoidance real pos loc
      let chunks := greedyChunks 6 ls
      have cn : chunks ≠ [] := greedyChunks_ne_nil 6 ne
      have valid := greedy_one_valid 6 ls hb succ
      have flat := greedyChunks_flatten 6 ls
      let l := chunks.getLast cn
      let trunk := chunks.dropLast
      have split : chunks = trunk ++ [l] := (List.dropLast_append_getLast cn).symm
      have hl : OneFinal 6 l := valid.last cn
      by_cases hz : trunk = []
      · have hls : ls = l.chains := by
          rw [←flat]
          change (chunks.map Chunk.chains).flatten = _
          rw [split,hz]
          simp
        have hL := ActualLedger559.last_len 6 (by decide) l hl
        have hC := ActualLedger559.count_each l
        norm_num [ActualLedger559.mean] at hL
        have hlo : (l.chains.sum : ℚ) ≤ 41*(l.chains.length : ℚ)+36 := by exact_mod_cast hL
        have hco : (l.chains.length : ℚ) ≤ 2 := by exact_mod_cast hC
        rw [hls]
        linarith
      · let f := trunk.getLast hz
        let w := trunk.dropLast
        have hs : trunk = w ++ [f] := (List.dropLast_append_getLast hz).symm
        have full : chunks = w ++ [f,l] := by rw [split,hs]; simp [List.append_assoc]
        have flat' : ((w++[f,l]).map Chunk.chains).flatten = ls := full ▸ flat
        have hi : ∀ c ∈ w, OneInterior 6 c := by
          intro c hc
          apply valid.interior c
          change c ∈ trunk
          rw [hs]; simp [hc]
        have hf : OneInterior 6 f := by
          apply valid.interior f
          change f ∈ trunk
          rw [hs]; simp
        exact ActualLedger559.priced20 s real flat' hi hf hl
    · have hlen1 : ls.length = 1 := by have := List.length_pos_iff.mpr ne; omega
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hlen1
      have hb := chain_bound_of_pure real basic.pure x (by simp [hx])
      have hq : (x : ℚ) ≤ (onePeriod 6 : ℕ) := by exact_mod_cast hb
      rw [hx]
      change (x : ℚ) ≤ (78 : ℚ) at hq
      norm_num
      linarith
  dsimp [ls] at out
  rw [chainLengths_sum,chainLengths_length] at out
  push_cast at out
  linarith

end SuperpermutationLowerBound.Refinement.Whole559
