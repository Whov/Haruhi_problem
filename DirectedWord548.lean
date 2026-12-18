import Mathlib.GroupTheory.OrderOfElement
import DirectedWord526
import DirectedLedger548
import SuperpermutationLowerBound.Refinement.ReturnPeriod
namespace DirectedWord548
set_option maxHeartbeats 1500000
open _root_.ChainReturns SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open DirectedPacking DirectedLedger526 DirectedLedger548 DirectedWord526

theorem gated_params (m r : ℕ) (hm : 4≤m) (hr : 2≤r) :
    SuperpermutationLowerBound.ChainReturns.Admissible (3*m+2) (gatedP m r) (gatedT m r) := by
  have hQ : (twoThreshold m:ℚ)=2*(m:ℚ)*((m:ℚ)+1) := by simp [twoThreshold]
  have hmQ : (4:ℚ)≤m := by exact_mod_cast hm
  have hμ0 := twoMean_threshold m (by omega)
  have hμ : (m:ℚ)+4 ≤ twoMean m := by
    have hprod := mul_nonneg (show (0:ℚ)≤m by positivity) (show (0:ℚ)≤(m:ℚ)-4 by linarith)
    nlinarith
  have hμ' : (12:ℚ)≤twoMean m := by
    have hprod := mul_nonneg (show (0:ℚ)≤m by positivity) (show (0:ℚ)≤(m:ℚ)-4 by linarith)
    nlinarith
  have hδ : (TightLedger547.stride m:ℚ)/(2*(r:ℚ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    unfold TightLedger547.stride
    split <;> push_cast <;> linarith [show (1:ℚ)≤r by exact_mod_cast (show 1≤r by omega)]
  have hplus : 0≤((TightLedger547.stride m:ℚ)-1)/(2*(r:ℚ)) ∧
      ((TightLedger547.stride m:ℚ)-1)/(2*(r:ℚ)) ≤ 1 := by
    unfold TightLedger547.stride
    split <;> push_cast
    all_goals constructor
    all_goals first | positivity | (apply (div_le_iff₀ (by positivity)).mpr; linarith [show (1:ℚ)≤r by exact_mod_cast (show 1≤r by omega)])
  have hpt : gatedP m r≤gatedT m r := by unfold gatedP newP gatedT priceP priceT; linarith
  have hp : 0≤gatedP m r := by unfold gatedP newP priceP; linarith
  have ht : 0<gatedT m r := by unfold gatedT priceT; linarith
  refine ⟨by omega,hp,hpt,ht,?_⟩
  have hscale : (10:ℚ)≤((3*m+2:ℕ):ℚ)-4 := by push_cast; linarith
  have hmul := mul_le_mul_of_nonneg_left hscale ht.le
  have hrel : 4*gatedP m r+6 ≤ gatedT m r*10 := by unfold gatedP newP gatedT priceP priceT; linarith
  exact hrel.trans hmul

theorem gated_with_cap (m r : ℕ) (hm : 4≤m) (hr : 2≤r) (hcap : HasCap m r)
    (w : Almanac.Word (3*m+2+1)) (hw : Almanac.IsSuperpermutation (3*m+2+1) w) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+2+1) (gatedP m r) (gatedT m r) ≤ w.length := by
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by omega)
  · simpa only [Nat.add_sub_cancel] using gated_params m r hm hr
  · exact gated_packing m r hm hr hcap
  · intro p hl hp
    obtain ⟨u,v,he⟩ := hw p hp hl
    exact ⟨u,v,he.symm⟩

noncomputable def gatedOrder (m : ℕ) (hm : 4≤m) : ℕ := max 2 (capOrder m hm)

theorem gated_cap (m : ℕ) (hm : 4≤m) : HasCap m (gatedOrder m hm) := by
  intro hk p hp seg
  apply actual_identity_cell_avoidance (3*m+2) (by omega) p hp seg
  · exact repeatedCells_ne_nil (by simp [completedPair,completedChain]) (by unfold gatedOrder; omega)
  · simp only [aWord,repeatedCells_normalization]
    let f := cellNormalization (3*m+2) (by omega) (completedPair (twoMax m-1) (twoThreshold m-2))
    change f ^ gatedOrder m hm = 1
    have hd : orderOf f ∣ gatedOrder m hm := by
      change capOrder m hm ∣ max 2 (capOrder m hm)
      have hpos : 0<capOrder m hm := orderOf_pos _
      by_cases h : 2≤capOrder m hm
      · rw [max_eq_right h]
      · have h1 : capOrder m hm = 1 := by omega
        simp [h1]
    obtain ⟨k,hk⟩ := hd
    rw [hk,pow_mul,pow_orderOf_eq_one,one_pow]

theorem gated_generic (m : ℕ) (hm : 4≤m)
    (w : Almanac.Word (3*m+2+1)) (hw : Almanac.IsSuperpermutation (3*m+2+1) w) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+2+1)
      (gatedP m (gatedOrder m hm)) (gatedT m (gatedOrder m hm)) ≤ w.length :=
  gated_with_cap m _ hm (by unfold gatedOrder; omega) (gated_cap m hm) w hw

#print axioms gated_generic
end DirectedWord548
