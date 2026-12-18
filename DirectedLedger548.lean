import DirectedLedger526
import GateLedger548
namespace DirectedLedger548
open _root_.ChainReturns SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open DirectedPacking DirectedLedger526

noncomputable def gatedP (m r : ℕ) := newP m+((TightLedger547.stride m:ℚ)-1)/(2*(r:ℚ))
noncomputable def gatedT (m r : ℕ) := priceT m-(TightLedger547.stride m:ℚ)/(2*(r:ℚ))

theorem gated_sum (m r : ℕ) (hm : 4≤m) (hr : 2≤r)
    {hk : 7 ≤ 3*m+2+1} {p : OverlapPath (3*m+2+1)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains (3*m+2-2) ls seg.deficitString) (hcap : HasCap m r)
    (hbound : ∀ x ∈ ls, x ≤ twoMax m)
    (hsucc : TwoSuccessors m ls) (hne : ls ≠ []) :
    2*(ls.sum:ℚ) ≤ 2*gatedP m r + gatedT m r*((ls.length:ℚ)-1) := by
  let cs := greedyChunks (twoThreshold m) ls
  have hcs : cs ≠ [] := greedyChunks_ne_nil _ hne
  let fin := cs.getLast hcs
  let ys := cs.dropLast
  have hsplit : cs = ys ++ [fin] := (List.dropLast_concat_getLast hcs).symm
  have hvi := greedy_two_valid m ls hbound hsucc
  have hflat : (cs.map Chunk.chains).flatten = ls := greedyChunks_flatten _ _
  have hff : ((ys++[fin]).map Chunk.chains).flatten=ls := by rw [← hsplit,hflat]
  have hgeo := StrongGate547.actual_forbidden5 m hm seg H hff hvi.interior
  have hcc := actual_cap m r (by omega) seg H hcap hff (by simp)
  have hi' : ∀ t∈ys.map liftTile, PriceClass525.interior m t := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact lift_interior m u (hvi.interior u hu)
  have hf : -((m:ℚ)+4) ≤ score m fin := by
    have hl := twoFinal_loss m (by omega) fin (hvi.last hcs)
    have hsz : (fin.tile.chains:ℚ)≤2 := by cases fin <;> norm_num [Chunk.tile]
    unfold score; linarith
  have heval := score_sum m cs
  have happ : (cs.map (score m)).sum = (ys.map (score m)).sum+score m fin := by
    conv_lhs => rw [hsplit]
    simp
  rw [hflat,happ] at heval
  have hlc : ls.length ≤ 2*(ys.length+1) := by
    rw [← hflat]
    simpa only [hsplit,List.length_append,List.length_singleton] using chunks_le cs
  let D : ℚ := r
  let K : ℚ := (TightLedger547.stride m:ℤ)
  have hK : 1≤K ∧ K≤2 := by dsimp [K,TightLedger547.stride]; split <;> norm_num
  have hD : 1≤D := by dsimp [D]; linarith [show (2:ℚ)≤r by exact_mod_cast hr]
  have hyp : K*((ys.length:ℚ)-1) ≤ D*((ys.map (score m)).sum+2)+K*(D-1) := by
    generalize hyt : ys.map liftTile = ts
    cases ts with
    | nil =>
      have ey : ys=[] := List.map_eq_nil_iff.mp hyt
      simp [ey]
      have hk : 0≤K := by linarith [hK.1]
      have hnon := mul_nonneg hk (show 0≤D-1 by linarith [hD])
      nlinarith only [hk,hD,hnon]
    | cons x xs =>
      rw [hyt] at hcc hgeo hi'
      have e := GateLedger548.ledger_bound m r hm hr x xs hi' hcc hgeo
      have ef := congrArg (fun ys => (ys.map (PriceClass525.score m)).sum) hyt
      rw [List.map_map] at ef
      have ef' : (ys.map (score m)).sum =
          (((PriceClass525.score m x+(xs.map (PriceClass525.score m)).sum):ℤ):ℚ) := by
        rw [← lift_scores m (by omega) ys,ef]
        simp only [List.map_cons,List.sum_cons]
      have ee : K*(xs.length:ℚ) ≤ (r:ℚ) *
          ((((PriceClass525.score m x+(xs.map (PriceClass525.score m)).sum):ℤ):ℚ)+2)+K*((r:ℚ)-1) := by
        dsimp [K]; exact_mod_cast e
      have el := congrArg List.length hyt
      simp only [List.length_map,List.length_cons] at el
      have el' : (ys.length:ℚ)=(xs.length:ℚ)+1 := by exact_mod_cast el
      rw [el',ef']; dsimp [D]; linarith
  have hlc' : (ls.length:ℚ) ≤ 2*((ys.length:ℚ)+1) := by exact_mod_cast hlc
  have hlK := mul_le_mul_of_nonneg_left hlc' (show 0≤K/2 by linarith)
  have hmul : K*(ls.length:ℚ)/2-K*D-K ≤ D*((ys.map (score m)).sum+2) := by nlinarith only [hyp,hlK]
  have hDp : 0<D := by linarith
  have hdiv : (K*(ls.length:ℚ)/2-K*D-K)/D ≤ (ys.map (score m)).sum+2 :=
    (div_le_iff₀ hDp).2 (by simpa only [mul_comm] using hmul)
  have he : (K*(ls.length:ℚ)/2-K*D-K)/D = K*(ls.length:ℚ)/(2*D)-K-K/D := by field_simp <;> ring
  rw [he] at hdiv
  have hh : 2*(ls.sum:ℚ) ≤ (priceT m-K/(2*D))*(ls.length:ℚ)+(m+6)+K+K/D := by
    have hx : (priceT m-K/(2*D))*(ls.length:ℚ)=priceT m*(ls.length:ℚ)-K*(ls.length:ℚ)/(2*D) := by ring
    rw [hx]
    linarith only [hf,heval,hdiv]
  have heq : 2*gatedP m r+gatedT m r*((ls.length:ℚ)-1) =
      (priceT m-K/(2*D))*ls.length+(m+8)+(K-1)/D+K/(2*D) := by
    dsimp [gatedP,newP,gatedT,D,K,priceP,priceT]
    ring
  rw [heq]
  have hrem : (m+6:ℚ)+K+K/D≤(m+8)+(K-1)/D+K/(2*D) := by
    have h2 : 2≤D := by dsimp [D]; exact_mod_cast hr
    have hc : K/D-((K-1)/D+K/(2*D))=(2-K)/(2*D) := by field_simp <;> ring
    have hd : (2-K)/(2*D)≤2-K := (div_le_iff₀ (by positivity)).mpr (by
      nlinarith only [mul_nonneg (show 0≤2-K by linarith [hK.2]) (show 0≤2*D-1 by linarith)])
    linarith only [hc,hd]
  linarith only [hh,hrem]

open SuperpermutationLowerBound in
theorem gated_packing (m r : ℕ) (hm : 4 ≤ m) (hr : 2≤r) (hcap : HasCap m r) :
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+2+1) (by omega)
      (gatedP m r) (gatedT m r) := by
  intro P hP segment
  change ChainPacking (3*m+2-2) (gatedP m r) (gatedT m r) segment.deficitString
  have hn : 7 ≤ 3*m+2 := by omega
  have hold := actual_segment_returnAvoidance hn segment
  have hmod : (3*m+2) % 3 = 2 := by omega
  have hdiv : (3*m+2) / 3 = m := by omega
  have hperiod : period (3*m+2) = twoMax m + 1 := by
    simp [period, hmod, hdiv, twoMax]
    ring
  have hbasic : BasicCellAvoidance (3*m+2-2) (twoMax m+1)
      segment.deficitString := by simpa only [hperiod] using hold.basic
  have hlocal : ResidueTwoAvoidance (3*m+2-2) (twoThreshold m)
      segment.deficitString := by simpa [hdiv, twoThreshold] using hold.residueTwo hmod
  intro gaps hg before after hd
  let ls := chainLengths (3*m+2-2) gaps
  have hreal : RealizesChains (3*m+2-2) ls segment.deficitString :=
    realizes_chainLengths (by omega) hg hd
  have hpos : ∀ x ∈ ls, 1 ≤ x := chainLengths_positive _ gaps
  have hne : ls ≠ [] := chainLengthsFrom_nonempty _ 1 gaps
  have hs : 2 * (ls.sum : ℚ) ≤ 2 * gatedP m r + gatedT m r * ((ls.length : ℚ)-1) := by
    by_cases hl : 2 ≤ ls.length
    · have hb := chain_bound_of_basic (by omega : 1 ≤ twoMax m+1) hreal hpos hbasic hl
      simp only [Nat.add_sub_cancel] at hb
      exact gated_sum m r hm hr segment hreal hcap hb
        (twoSuccessors_of_avoidance (by omega) hreal hpos hlocal) hne
    · have hlen : ls.length = 1 := by
        have := List.length_pos_iff.mpr hne
        omega
      obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hlen
      have hb := chain_bound_of_pure hreal hbasic.pure x (by simp [hx])
      have hbQ : (x : ℚ) ≤ (twoMax m : ℚ) + 1 := by exact_mod_cast hb
      rw [hx]
      simp only [List.sum_singleton, List.length_cons, List.length_nil, Nat.zero_add,
        Nat.cast_one, sub_self, mul_zero, add_zero]
      have hplus : 0≤((TightLedger547.stride m:ℚ)-1)/(2*(r:ℚ)) := by
        apply div_nonneg _ (by positivity)
        unfold TightLedger547.stride
        split <;> norm_num
      unfold gatedP newP priceP
      have hh := twoMean_max m (by omega)
      linarith
  dsimp [ls] at hs
  rw [chainLengths_sum, chainLengths_length] at hs
  push_cast at hs
  simpa only [show 3*m+2-2-2 = 3*m-2 by omega, add_sub_cancel_right] using hs

#print axioms gated_packing
#print axioms gated_sum
end DirectedLedger548
