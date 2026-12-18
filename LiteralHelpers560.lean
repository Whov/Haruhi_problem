import Boundary559
import Bridge559
import ChunkCode559
import Clean558
import pairs.ChunkClassification

namespace SuperpermutationLowerBound.Refinement.LiteralHelpers560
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

end SuperpermutationLowerBound.Refinement.LiteralHelpers560
