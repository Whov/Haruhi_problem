import Boundary559
import Bridge559
import ChunkCode559
import Density558
import pairs.ChunkClassification

namespace SuperpermutationLowerBound.Refinement.Literal559
open ChainReturns

def label (g : ℕ) : Chunk → Price558.Tile
  | .single _ => 3
  | .pair x y => Stitch559.code (onePeriod g-1) (g-1) x y

theorem pair_cells (g x y : ℕ) (h : label g (.pair x y) ≠ 3) :
    Boundary559.cells [.pair x y] =
      (Chart558.tile g (label g (.pair x y)).val).flatMap Chart558.expand := by
  have hxy := Stitch559.code_literal h
  have h₁ : x = g*(2*g+1)-1-(if (label g (.pair x y)).val=1 then 1 else 0) :=
    hxy.1
  have h₂ : y = g-1-(if (label g (.pair x y)).val=2 then 1 else 0) := hxy.2
  simp only [Boundary559.cells, List.map_singleton,List.flatten_singleton,Chunk.chains,
    completed_pair_chains,completedPair,completedChain,Chart558.tile,
    ← h₁,← h₂,Chart558.chain]
  simp [Chart558.expand,List.flatMap_append]

theorem cells_render (g : ℕ) (w : List Chunk)
    (h : ∀ c ∈ w, label g c ≠ 3) :
    Boundary559.cells w = Chart558.bare g (w.map (fun c => (label g c).val)) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have hc := h c (by simp)
    have hw := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have cc : Boundary559.cells (c::w) = Boundary559.cells [c] ++ Boundary559.cells w := by
      simp [Boundary559.cells,completedChains_append]
    rw [cc,hw]
    change _ = Chart558.bare g ([(label g c).val] ++ _)
    rw [Chart558.bare_append]
    cases c with
    | single x => exact False.elim (hc rfl)
    | pair x y =>
      rw [pair_cells g x y hc]
      simp [Chart558.bare]

theorem local17 {hk : 7 ≤ 17} {p : OverlapPath 17} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) (w : List Chunk)
    (bit : Bool) (h : ∀ c ∈ w, label 5 c ≠ 3)
    (hf : CellFactor 14 (Boundary559.cells w ++ [bit]) seg.deficitString) :
    7*w.length ≤ 202*Price558.losses (w.map (label 5))+217 := by
  have hc := Bridge559.actual_clean (v:=9) seg _ hf
  rw [cells_render 5 w h] at hc
  have hclean : Chart558.Clean 16
      ((Chart558.program 5 ((w.map (label 5)).map Fin.val) bit).flatMap Chart558.expand) := by
    rw [Chart558.render,List.map_map]
    exact hc
  simpa only [List.length_map] using Chart558.density17 _ _ hclean

theorem local20 {hk : 7 ≤ 20} {p : OverlapPath 20} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) (w : List Chunk)
    (bit : Bool) (h : ∀ c ∈ w, label 6 c ≠ 3)
    (hf : CellFactor 17 (Boundary559.cells w ++ [bit]) seg.deficitString) :
    8*w.length ≤ 143*Price558.losses (w.map (label 6))+161 := by
  have hc := Bridge559.actual_clean (v:=12) seg _ hf
  rw [cells_render 6 w h] at hc
  have hclean : Chart558.Clean 19
      ((Chart558.program 6 ((w.map (label 6)).map Fin.val) bit).flatMap Chart558.expand) := by
    rw [Chart558.render,List.map_map]
    exact hc
  simpa only [List.length_map] using Chart558.density20 _ _ hclean

#print axioms local17
#print axioms local20
end SuperpermutationLowerBound.Refinement.Literal559
