import Bridge559
import Coord560
import Algebra560

namespace SuperpermutationLowerBound.Refinement.UniformY560

end SuperpermutationLowerBound.Refinement.UniformY560

namespace SuperpermutationLowerBound.Refinement.UniformY560
open Chart558

set_option maxHeartbeats 12000000
/-- A Y tile followed by all but one of an efficient-pair return.
The shared address is in the last full row near the end of its first chain,
rather than at the tile boundary. -/
theorem exclude {x : ℕ} (hx : 6 ≤ x) {hk : 7 ≤ x+8} {p : OverlapPath (x+8)}
    {hp : IsBlockAligned p} (s : BlockAlignedLightSegment hk p hp)
    (u v r : ℕ) (hu : 2 ≤ u) (hv : 2 ≤ v) (hr : 0 < r)
    (period : (cellG (x+7) (by omega))^(u+1)=1)
    (ret : (cellRho (x+7) (by omega) * (cellG (x+7) (by omega))^v *
      cellRho (x+7) (by omega) * (cellG (x+7) (by omega))^u)^r=1) :
    ¬ CellFactor (x+5)
      (completedPair u (v-1) ++ repeatedCells (completedPair u v) (r-1) ++ [false])
      s.deficitString := by
  let n := x+7
  let G := cellG n (by omega)
  let ρ := cellRho n (by omega)
  let a := List.replicate (u-2) false
  let e := repeatedCells (completedPair u v) (r-1)
  let c := completedPair u (v-1) ++ e
  let ws := c++[false]
  let mid := true :: (completedChain (v-1) ++ e)
  have hcut : c = a ++ false :: mid := by
    dsimp [c,a,mid,completedPair]
    unfold completedChain
    rw [show u-1=(u-2)+1 by omega,List.replicate_add]
    simp [List.append_assoc]
  have hc : ws = c ++ false :: [] := rfl
  have ha : ws = a ++ false :: (mid++[false]) := by
    change c++[false] = _
    rw [hcut]
    simp [List.append_assoc]
  have len : (cellWord (x+5) a).length+(x+4) < (cellWord (x+5) c).length+0 := by
    rw [hcut,cellWord_append,cellWord_cons]
    simp [cellDigits]
  have left : (SlotDetector.norm (v:=x) a).symm = G^3 := by
    change (cellNormalization n (by omega) a).symm = _
    rw [show a = List.replicate (u-2) false from rfl,cellNormalization_replicate_false]
    change (G^(u-2))⁻¹=G^3
    symm
    apply eq_inv_iff_mul_eq_one.mpr
    rw [←pow_add,show 3+(u-2)=u+1 by omega]
    exact period
  have right : (SlotDetector.norm (v:=x) c).symm = G * ρ⁻¹ * G * ρ * G⁻¹ := by
    change (cellNormalization n (by omega) (completedPair u (v-1) ++ e)).symm = _
    rw [cellNormalization_append,show e = repeatedCells _ _ from rfl,repeatedCells_normalization,
      completedPair_normalization n _ u v (by omega) (by omega),
      completedPair_normalization n _ u (v-1) (by omega) (by omega)]
    exact Algebra560.y_return G ρ u v r (by omega) hr period ret
  change ¬ CellFactor (x+5) ws s.deficitString
  apply SlotDetector.exclusion s ws a c false false _ [] ha hc (x+4) 0 0 2
    (by simp) (by simp) (by simp) (by simp) len
  intro i
  rw [left,right]
  apply Fin.ext
  have h := Coord560.coordinate n i.val (by omega) (by have := i.isLt; omega)
  change ((G^3) (SlotDetector.index (x+4) 0 i)).val =
    ((G * ρ⁻¹ * G * ρ * G⁻¹) (SlotDetector.index 0 2 i)).val
  have gp : G^3=G*G*G := by rw [show (3:ℕ)=2+1 by decide,pow_succ,pow_two]
  rw [gp]
  have gval (j : Fin (n+1)) : (G j).val = Coord560.GF n j.val := rfl
  have ginv (j : Fin (n+1)) : (G⁻¹ j).val = Chart558.G n j.val := rfl
  have rval (j : Fin (n+1)) : (ρ j).val = Coord560.RF n j.val := rfl
  have rinv (j : Fin (n+1)) : (ρ⁻¹ j).val = R n j.val := rfl
  simp only [Equiv.Perm.mul_apply,gval,ginv,rval,rinv,Bridge559.index_val]
  change Coord560.GF n (Coord560.GF n (Coord560.GF n (index n (x+4) 0 i.val))) =
    Coord560.GF n (R n (Coord560.GF n (Coord560.RF n (Chart558.G n (index n 0 2 i.val)))))
  have rotId : rot n 0 i.val=i.val := by
    by_cases hh : i.val<n
    · simp [rot,hh,Nat.mod_eq_of_lt hh]
    · simp [rot,hh]
  have hs : x+4-1=n-4 := by dsimp [n]; omega
  simp only [index,show x+4≠0 by omega,if_false,ite_true,hs,rotId]
  exact h

#print axioms exclude
end SuperpermutationLowerBound.Refinement.UniformY560
