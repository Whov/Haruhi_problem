import LedgerCore569
import bridge.GenericTransfer
import AlmanacDefs
import pairs.ActualOne
import Density569
namespace SuperpermutationLowerBound.Refinement.LiteralCore569
open _root_.ChainReturns
set_option maxHeartbeats 3000000
theorem local569 {hk : 7 ≤ 17} {p : OverlapPath 17} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) (w : List Chunk)
    (bit : Bool) (h : ∀ c ∈ w, label 5 c ≠ 3)
    (hf : CellFactor 14 (Boundary559.cells w ++ [bit]) seg.deficitString) :
    34*w.length ≤ 981*Price558.losses (w.map (label 5))+1060 := by
  have hc := Bridge559.actual_clean (v:=9) seg _ hf
  rw [cells_render 5 w h] at hc
  have hclean : Chart558.Clean 16
      ((Chart558.program 5 ((w.map (label 5)).map Fin.val) bit).flatMap Chart558.expand) := by
    rw [Chart558.render,List.map_map]
    exact hc
  simpa only [List.length_map] using Chart558.density569 _ _ hclean


end SuperpermutationLowerBound.Refinement.LiteralCore569
namespace SuperpermutationLowerBound.Refinement.LedgerCore569
open _root_.ChainReturns
set_option maxHeartbeats 3000000
theorem priced569 {hk : 7 ≤ 17} {p : OverlapPath 17} {hp : IsBlockAligned p}
    (s : BlockAlignedLightSegment hk p hp)
    {ls : List ℕ} (real : RealizesChains 14 ls s.deficitString)
    {w : List Chunk} {f l : Chunk}
    (flat : ((w++[f,l]).map Chunk.chains).flatten = ls)
    (hi : ∀ c ∈ w, OneInterior 5 c)
    (hf : OneInterior 5 f) (hl : OneFinal 5 l) :
    2*(ls.sum : ℚ) ≤ 108170/981 + (56864/981 : ℚ)*((ls.length : ℚ)-1) := by
  have pay := Stitch559.mapped_charge (cheap 5) (loss 5)
    (a:=34) (b:=981) (C:=1060) (by decide) w
    (fun x hx h => separator 5 (by decide) x (hi x hx) h) (by
      intro left mid right he hcheap
      obtain ⟨bit,hbit⟩ := Boundary559.boundary_factor real flat rfl ⟨left,right,he.symm⟩
      have hgood : ∀ c ∈ mid, LiteralCore569.label 5 c ≠ 3 := by simpa [cheap] using hcheap
      have hh := LiteralCore569.local569 s mid bit hgood hbit
      rwa [price_list 5 (by decide) mid hcheap] at hh)
  have hcnt := count w
  have hlenf := count_each f
  have hlenl := count_each l
  have intsum := interior_sum 5 (by decide) w hi
  have hfs := interior_len 5 (by decide) f hf
  have hls := last_len 5 (by decide) l hl
  simp only [show mean 5=29 by decide] at intsum hfs hls
  have hsplit : ls = (w.map Chunk.chains).flatten ++ f.chains ++ l.chains := by
    rw [←flat]; simp [List.append_assoc]
  have hchains : ls.length ≤ 2*w.length+4 := by
    rw [hsplit]; simp only [List.length_append]; omega
  have hlen : ls.sum + losses 5 w ≤ 29*ls.length+25 := by
    rw [hsplit]; simp only [List.sum_append,List.length_append,Nat.mul_add]; omega
  have hp : 34*(w.length : ℤ) ≤ 981*(losses 5 w : ℤ)+1060 := by exact_mod_cast pay
  have hc : (ls.length : ℤ) ≤ 2*(w.length : ℤ)+4 := by exact_mod_cast hchains
  have hL : (ls.sum : ℤ)+(losses 5 w : ℤ) ≤ 29*(ls.length : ℤ)+25 := by exact_mod_cast hlen
  have hex := Stitch559.transfer569 hp hc hL
  have hq : 1962*(ls.sum : ℚ) ≤ 56864*(ls.length : ℚ)+51306 := by exact_mod_cast hex
  linarith


end SuperpermutationLowerBound.Refinement.LedgerCore569
namespace SuperpermutationLowerBound.Refinement.Whole569
open _root_.ChainReturns
set_option maxHeartbeats 3000000
set_option maxHeartbeats 3000000
theorem actual569 {hk : 7 ≤ 17} {p : OverlapPath 17} {hp : IsBlockAligned p}
    (s : BlockAlignedLightSegment hk p hp) :
    ChainPacking 14 (54085/981) (56864/981) s.deficitString := by
  have avoid := actual_segment_returnAvoidance (n:=16) (by decide) s
  have loc : ResidueOneAvoidance 14 5 s.deficitString := avoid.residueOne (by decide)
  have basic : BasicCellAvoidance 14 (onePeriod 5) s.deficitString := by
    simpa only [show period 16 = onePeriod 5 by decide] using avoid.basic
  intro gaps hg before after hd
  let ls := chainLengths 14 gaps
  have real : RealizesChains 14 ls s.deficitString := realizes_chainLengths (by decide) hg hd
  have pos : ∀ x ∈ ls, 1 ≤ x := chainLengths_positive 14 gaps
  have ne : ls ≠ [] := chainLengthsFrom_nonempty 14 1 gaps
  have out : 2*(ls.sum : ℚ) ≤ (108170/981 : ℚ)+(56864/981)*((ls.length : ℚ)-1) := by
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
        have hL := LedgerCore569.last_len 5 (by decide) l hl
        have hC := LedgerCore569.count_each l
        norm_num [LedgerCore569.mean] at hL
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
        exact LedgerCore569.priced569 s real flat' hi hf hl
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


end SuperpermutationLowerBound.Refinement.Whole569
namespace Word569
open SuperpermutationLowerBound.ChainReturns
open SuperpermutationLowerBound.Refinement.Whole569
theorem lower17_new (w : Almanac.Word 17) (hw : Almanac.IsSuperpermutation 17 w) :
    377929702571000 ≤ w.length := by
  have h : bound 17 (54085/981) (56864/981) ≤ w.length := by
    apply word_bound_of_actualPacking (by decide)
    · constructor <;> norm_num
    · intro p hp s
      exact actual569 s
    · intro v hl hp
      obtain ⟨u,z,he⟩ := hw v hp hl
      exact ⟨u,z,he.symm⟩
  have he : bound 17 (54085/981) (56864/981) = 377929702571000 := by
    unfold bound lam intercept
    dsimp only
    rw [←Int.ceil_toNat,Rat.ceil_def']
    decide +kernel
  rwa [he] at h


/-- A stronger lower bound at alphabet size 17. -/
def Claim : Prop :=
  Almanac.LowerBoundAt 17 377929702571000

theorem checked : Claim := lower17_new
#print axioms lower17_new
#print axioms checked
end Word569
