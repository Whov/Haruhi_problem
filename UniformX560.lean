import pairs.PeriodicReturns
import Algebra560
namespace SuperpermutationLowerBound.Refinement.UniformX560

/- An X tile deletes one full cell from the first chain of an E tile.
The first regular cell of the next tile inserts it back at the other end. -/
/-- Uniform exclusion of an X tile, a return-length stretch of E tiles less
one, and the first regular cell of the following tile. No alphabet
specialization or coordinate search appears in this implication. -/
theorem exclude {n : ℕ} (hn : 7 ≤ n) {hk : 7 ≤ n+1} {p : OverlapPath (n+1)}
    {hp : IsBlockAligned p} (s : BlockAlignedLightSegment hk p hp)
    (u v r : ℕ) (hu : 2 ≤ u) (hv : 1 ≤ v) (hr : 0 < r)
    (ret : (cellRho n hn * (cellG n hn)^v * cellRho n hn * (cellG n hn)^u)^r = 1) :
    ¬ CellFactor (n-2)
      (completedPair (u-1) v ++ repeatedCells (completedPair u v) (r-1) ++ [false])
      s.deficitString := by
  apply actual_identity_cell_avoidance n hn p hp s
  · simp
  rw [cellNormalization_append,cellNormalization_append,repeatedCells_normalization,
      completedPair_normalization n hn u v (by omega) hv,
      completedPair_normalization n hn (u-1) v (by omega) hv]
  have ex : cellNormalization n hn [false] = cellG n hn := by simp
  rw [ex]
  let G := cellG n hn
  let A := cellRho n hn * G^v * cellRho n hn * G^u
  have step : cellRho n hn * G^v * cellRho n hn * G^(u-1) = A * G⁻¹ := by
    have hpow : G^u = G^(u-1)*G := by
      rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤u)]
    dsimp [A]
    rw [hpow]
    simp [mul_assoc]
  rw [show cellRho n hn * G^v * cellRho n hn * G^u = A from rfl]
  rw [step]
  exact Algebra560.group_cancel G A r hr ret

#print axioms exclude
end SuperpermutationLowerBound.Refinement.UniformX560
