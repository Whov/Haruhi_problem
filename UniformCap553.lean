import UniformSlot553
import UniformIndex553
import UniformGeometry553
namespace UniformCap553
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open SuperpermutationLowerBound.Refinement.SlotDetector
open PaidMotif
set_option maxHeartbeats 2000000

theorem slot_relation (v : ℕ) (hv : 18≤v+7) (i : Fin (v+8)) :
    let G := cellG (v+7) (by omega)
    let ρ := cellRho (v+7) (by omega)
    let A := ρ*G⁻¹^2
    let B := ρ*G⁻¹
    (G^4) (index (v:=v) (v+4) 2 i) =
      (A⁻¹*B⁻¹*A⁻¹*B*A*B*A⁻¹*B⁻¹) (index (v:=v) 0 0 i) := by
  intro G ρ A B
  have g4 : G^4 = G*(G*(G*G)) := by
    simp only [pow_succ,pow_zero,one_mul,mul_assoc]
  have ai : A⁻¹=G^2*ρ⁻¹ := by
    dsimp only [A]
    rw [mul_inv_rev,inv_pow,inv_inv]
  have bi : B⁻¹=G*ρ⁻¹ := by
    dsimp only [B]
    rw [mul_inv_rev,inv_inv]
  let I := index (v:=v) (v+4) 2 i
  have fg (x : Fin (v+8)) : (G x).val = cellGValue (v+7) x.val :=
    cellG_apply_val _ _ _
  have fi (x : Fin (v+8)) : (G⁻¹ x).val = cellGInverseValue (v+7) x.val :=
    cellG_symm_apply_val _ _ _
  have fr (x : Fin (v+8)) : (ρ x).val = cellRhoValue (v+7) x.val :=
    cellRho_apply_val _ _ _
  have fri (x : Fin (v+8)) : (ρ⁻¹ x).val = cellRhoInverseValue (v+7) x.val :=
    cellRho_symm_apply_val _ _ _
  have fy (x : Fin (v+8)) : (cellY (v+7) (by omega) x).val = cellYValue (v+7) x.val :=
    cellY_apply_val _ _ _
  have fI : I.val = UniformSlot553.iValue (v+7) i.val := UniformIndex553.index_value v hv i
  have eq : (G) ((G) ((G) ((G) (I)))) = (G) ((G) ((ρ⁻¹) ((G) ((ρ⁻¹) ((G) ((G) ((ρ⁻¹) ((ρ) ((G⁻¹) ((ρ) ((G⁻¹) ((G⁻¹) ((ρ) ((G⁻¹) ((G) ((G) ((ρ⁻¹) ((G) ((ρ⁻¹) ((cellY (v+7) (by omega)) (i))))))))))))))))))))) := by
    apply Fin.ext
    have H := UniformSlot553.coordinate (v+7) i.val hv (by omega)
    unfold UniformSlot553.EqCoord at H
    simpa only [fg,fi,fr,fri,fy,fI] using H
  calc
    _ = (G) ((G) ((G) ((G) (I)))) := by
      rewrite [g4]
      rfl
    _ = (G) ((G) ((ρ⁻¹) ((G) ((ρ⁻¹) ((G) ((G) ((ρ⁻¹) ((ρ) ((G⁻¹) ((ρ) ((G⁻¹) ((G⁻¹) ((ρ) ((G⁻¹) ((G) ((G) ((ρ⁻¹) ((G) ((ρ⁻¹) ((cellY (v+7) (by omega)) (i))))))))))))))))))))) := eq
    _ = _ := by
      rewrite [ai,bi,pow_two G,UniformIndex553.zeroth_index]
      simp only [A,B,pow_two,Equiv.Perm.mul_apply]

/-- A literal collision in three copies. The required pair order is
only the established algebraic return of the longer alternating pair. -/
theorem triple_excludes (v b R : ℕ) (hv : 18≤v+7) (hb : 4≤b) (hR : 4≤R)
    (hG : (cellG (v+7) (by omega))^(b+1)=1)
    (hPair : (cellNormalization (v+7) (by omega) (completedPair (b-1) b))^R=1)
    {hk : 7≤v+8} {p : OverlapPath (v+8)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (v+5) (repeatedCells (cells b (R-1)) 3) seg.deficitString :=
  UniformGeometry553.triple_excludes_from_slots v b R hv hb hR hG hPair (slot_relation v hv) seg

#print axioms triple_excludes
end UniformCap553
