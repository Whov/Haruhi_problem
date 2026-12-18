import Mathlib.GroupTheory.OrderOfElement
import DirectedLedger526
import SuperpermutationLowerBound.Refinement.ReturnPeriod
namespace DirectedWord526
open _root_.ChainReturns SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open DirectedPacking DirectedLedger526

theorem new_params (m r : ℕ) (hm : 4≤m) :
    SuperpermutationLowerBound.ChainReturns.Admissible (3*m+2) (newP m) (newT m r) := by
  have hQ : (twoThreshold m:ℚ)=2*(m:ℚ)*((m:ℚ)+1) := by simp [twoThreshold]
  have hmQ : (4:ℚ)≤m := by exact_mod_cast hm
  have hμ0 := twoMean_threshold m (by omega)
  have hμ : (m:ℚ)+4 ≤ twoMean m := by
    have hprod := mul_nonneg (show (0:ℚ)≤m by positivity) (show (0:ℚ)≤(m:ℚ)-4 by linarith)
    nlinarith
  have hμ' : (12:ℚ)≤twoMean m := by
    have hprod := mul_nonneg (show (0:ℚ)≤m by positivity) (show (0:ℚ)≤(m:ℚ)-4 by linarith)
    nlinarith
  have hδ : 1/(2*((r:ℚ)+2)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [show (0:ℚ)≤r by positivity])
  have hpt : newP m≤newT m r := by unfold newP newT priceP priceT; linarith
  have hp : 0≤newP m := by unfold newP priceP; linarith
  have ht : 0<newT m r := by unfold newT priceT; linarith
  refine ⟨by omega,hp,hpt,ht,?_⟩
  have hscale : (10:ℚ)≤((3*m+2:ℕ):ℚ)-4 := by push_cast; linarith
  have hmul := mul_le_mul_of_nonneg_left hscale ht.le
  have hrel : 4*newP m+6 ≤ newT m r*10 := by unfold newP newT priceP priceT; linarith
  exact hrel.trans hmul

theorem word_with_cap (m r : ℕ) (hm : 4≤m) (hr : 1≤r) (hcap : HasCap m r)
    (w : Almanac.Word (3*m+2+1)) (hw : Almanac.IsSuperpermutation (3*m+2+1) w) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+2+1) (newP m) (newT m r) ≤ w.length := by
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by omega)
  · simpa only [Nat.add_sub_cancel] using new_params m r hm
  · exact new_packing m r hm hr hcap
  · intro p hl hp
    obtain ⟨u,v,he⟩ := hw p hp hl
    exact ⟨u,v,he.symm⟩

noncomputable def capOrder (m : ℕ) (hm : 4≤m) : ℕ :=
  orderOf (cellNormalization (3*m+2) (by omega) (completedPair (twoMax m-1) (twoThreshold m-2)))

theorem periodic_cap (m : ℕ) (hm : 4≤m) : HasCap m (capOrder m hm) := by
  intro hk p hp seg
  apply actual_identity_cell_avoidance (3*m+2) (by omega) p hp seg
  · apply repeatedCells_ne_nil (by simp [completedPair,completedChain])
    exact orderOf_pos _
  · simp only [aWord,repeatedCells_normalization,capOrder,pow_orderOf_eq_one]

theorem word_generic (m : ℕ) (hm : 4≤m)
    (w : Almanac.Word (3*m+2+1)) (hw : Almanac.IsSuperpermutation (3*m+2+1) w) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+2+1)
      (newP m) (newT m (capOrder m hm)) ≤ w.length :=
  word_with_cap m _ hm (orderOf_pos _) (periodic_cap m hm) w hw

#print axioms word_generic
end DirectedWord526
