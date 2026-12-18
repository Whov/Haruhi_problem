import pairs.CompletedFactors
import SuperpermutationLowerBound.Refinement.ChainTrapEncoding

namespace SuperpermutationLowerBound.Refinement.Boundary559
open ChainReturns

def cells (w : List Chunk) : List Bool := completedChains (w.map Chunk.chains).flatten

theorem chunk_cells_ne (c : Chunk) : completedChains c.chains ≠ [] := by
  cases c <;> simp [Chunk.chains, completedChains, completedChain]

/-- Lift a factor of the priced trunk plus its first following cell.
Adapted from Jaehun Jung, Almanac #52, LitBound/Actual.lean. -/
theorem boundary_factor {a : ℕ} {ls d : List ℕ} (H : RealizesChains a ls d)
    {chunks pre : List Chunk} {f l : Chunk} {middle : List Chunk}
    (flat : (chunks.map Chunk.chains).flatten = ls) (split : chunks = pre ++ [f,l])
    (hit : middle <:+: pre) :
    ∃ b : Bool, CellFactor a (cells middle ++ [b]) d := by
  obtain ⟨left,right,he⟩ := hit
  have useNext (c : Chunk) (tail : List Chunk) (ht : tail ≠ [])
      (hs : chunks = left ++ (middle ++ [c]) ++ tail) :
      ∃ b, CellFactor a (cells middle ++ [b]) d := by
    have hf := completed_chunk_factor flat (by simp : middle ++ [c] ≠ []) ht hs
    rw [List.map_append,List.flatten_append,List.map_singleton,List.flatten_singleton,
      completedChains_append] at hf
    obtain ⟨b,bs,hb⟩ := List.exists_cons_of_ne_nil (chunk_cells_ne c)
    rw [hb] at hf
    exact ⟨b, H _ ((show MarkFactor (cells middle ++ [b])
      (cells middle ++ b::bs) from ⟨[],bs,by simp⟩).trans hf)⟩
  cases right with
  | nil => apply useNext f [l] (by simp); simp [split,←he,List.append_assoc]
  | cons c after =>
    apply useNext c (after ++ [f,l]) (by simp)
    simp [split,←he,List.append_assoc]

#print axioms boundary_factor
end SuperpermutationLowerBound.Refinement.Boundary559
