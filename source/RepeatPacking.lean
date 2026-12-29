import RepeatScore
import DirectedPacking
import pairs.PeriodicReturns
import pairs.CompletedFactors

/-!
The branch K = 3m+3 with the efficient pair charged for closing up.
`R` is any number of repetitions after which the efficient pair acts trivially.
-/

namespace RepeatPacking
open _root_.ChainReturns SuperpermutationLowerBound SuperpermutationLowerBound.Refinement

/-- One efficient pair, as a permutation of the 3m+3 coordinates. -/
def starMap (m : ℕ) (hn : 7 ≤ 3*m+2) : Equiv.Perm (Fin (3*m+2+1)) :=
  cellRho (3*m+2) hn * (cellG (3*m+2) hn) ^ (twoThreshold m - 2) *
    cellRho (3*m+2) hn * (cellG (3*m+2) hn) ^ (twoMax m - 1)

theorem score_eq (m : ℕ) (hm : 4 ≤ m) (c : Chunk) :
    DirectedPacking.score m c = (iscore m c : ℚ) := by
  have hv : 2 ≤ twoThreshold m := by have := (sizes m hm).2; omega
  have hmean := twoMean_twice m
  rw [Nat.cast_sub hv] at hmean
  cases c <;>
    simp only [DirectedPacking.score, iscore, Chunk.tile, Tile.loss] <;> push_cast at * <;>
    linarith

theorem score_sum_eq (m : ℕ) (hm : 4 ≤ m) (cs : List Chunk) :
    (cs.map (DirectedPacking.score m)).sum = ((cs.map (iscore m)).sum : ℤ) := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih, score_eq m hm c]

theorem chains_last (c : Chunk) : ∃ pre, c.chains = pre ++ [lastChain c] := by
  cases c with
  | single x => exact ⟨[], rfl⟩
  | pair x y => exact ⟨[x], rfl⟩

theorem actual_good (m : ℕ) (hm : 4 ≤ m)
    {hk : 7 ≤ 3*m+2+1} {p : OverlapPath (3*m+2+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp)
    {ls : List ℕ} (H : RealizesChains (3*m+2-2) ls segment.deficitString)
    {cs tail : List Chunk} (hcs : ((cs ++ tail).map Chunk.chains).flatten = ls) :
    AllGood m cs := by
  intro pre x y post he b hy hb
  by_contra hbad
  obtain ⟨u, hu⟩ := chains_last x
  apply actual_directed_chain_triple m (by omega) segment H
    (x := lastChain x) (y := b) (by omega) hb
    (pre := (pre.map Chunk.chains).flatten ++ u)
    (post := ((post ++ tail).map Chunk.chains).flatten)
  rw [← hcs, he, hy]
  simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, hu]
  simp [Chunk.chains, List.append_assoc]

theorem star_runs {a m R : ℕ} (hR : 0 < R) (e : ℕ) (he : 0 < e)
    {ls d : List ℕ} (H : RealizesChains a ls d) {cs : List Chunk} {fin : Chunk}
    (hcs : ((cs ++ [fin]).map Chunk.chains).flatten = ls)
    (havoid : ¬ CellFactor a
      (repeatedCells (completedPair (twoMax m - 1) (twoThreshold m - 2)) R) d) :
    ShortZeroRuns R (cs.map (fun c => (cost m e c : ℚ))) := by
  apply shortZeroRuns_of_map
  intro before middle after hsplit hz
  have hmiddle : middle = List.replicate middle.length (star m) := by
    apply List.eq_replicate_of_mem
    intro c hc
    have h := hz c hc
    by_contra hne
    simp only [cost, hne, ↓reduceIte] at h
    have : (e : ℚ) = 0 := by exact_mod_cast h
    have : e = 0 := by exact_mod_cast this
    omega
  by_contra hbad
  have hle : R ≤ middle.length := by omega
  have hrep : middle = List.replicate R (star m) ++
      List.replicate (middle.length - R) (star m) := by
    rw [← List.replicate_add, Nat.add_sub_of_le hle]
    exact hmiddle
  have hf := repeated_pair_factor_of_chunks (chunks := cs ++ [fin]) hcs
    (twoMax m - 1) (twoThreshold m - 2) R hR
    (before := before)
    (after := List.replicate (middle.length - R) (star m) ++ after ++ [fin]) (by simp)
    (by
      rw [hsplit]
      conv_lhs => rw [hrep]
      simp only [star, List.append_assoc])
  exact havoid (H _ hf)

theorem chains_le (cs : List Chunk) :
    ((cs.map Chunk.chains).flatten).length ≤ 2 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    cases c <;> simp [Chunk.chains] at * <;> omega

def priceP (m : ℕ) : ℚ := twoMean m + ((m : ℚ) + 9)/2
def priceT (m e R : ℕ) : ℚ := 2 * twoMean m - 1 - e / (2 * R)

theorem sum_repeat (m e R : ℕ) (hm : 4 ≤ m) (he : e ≤ 2) (hem : e + 3 ≤ m)
    (hepos : 0 < e) (hR : 0 < R)
    {hk : 7 ≤ 3*m+2+1} {p : OverlapPath (3*m+2+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains (3*m+2-2) ls segment.deficitString)
    (havoid : ¬ CellFactor (3*m+2-2)
      (repeatedCells (completedPair (twoMax m - 1) (twoThreshold m - 2)) R)
      segment.deficitString)
    (hbound : ∀ x ∈ ls, x ≤ twoMax m)
    (hsucc : TwoSuccessors m ls) (hne : ls ≠ []) :
    2 * (ls.sum : ℚ) ≤ 2 * priceP m + priceT m e R * ((ls.length : ℚ)-1) := by
  let cs := greedyChunks (twoThreshold m) ls
  have hcs : cs ≠ [] := greedyChunks_ne_nil _ hne
  let fin := cs.getLast hcs
  have hsplit : cs = cs.dropLast ++ [fin] := (List.dropLast_concat_getLast hcs).symm
  have hvalid := greedy_two_valid m ls hbound hsucc
  have hflatten : (cs.map Chunk.chains).flatten = ls := greedyChunks_flatten _ _
  have hflat' : ((cs.dropLast ++ [fin]).map Chunk.chains).flatten = ls := by
    rw [← hsplit]; exact hflatten
  have htotal := total m e hm he hem cs.dropLast hvalid.interior
    (actual_good m hm segment H hflat')
  have hruns := star_runs hR e hepos H hflat' havoid
  have hcount := shortZeroRuns_length_loss (ε := (e : ℚ)) _ (by positivity) (by
    intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    simp only [cost]
    split_ifs <;> simp) hruns
  have hcast : (cs.dropLast.map (fun c => (cost m e c : ℚ))).sum =
      (((cs.dropLast.map (cost m e)).sum : ℤ) : ℚ) := by
    induction cs.dropLast with
    | nil => simp
    | cons c l ih => simp [ih]
  rw [hcast, List.length_map] at hcount
  have hlen : ls.length ≤ 2 * (cs.dropLast.length + 1) := by
    have h := chains_le (cs.dropLast ++ [fin])
    rw [hflat'] at h
    simpa using h
  have hlenQ : (ls.length : ℚ) ≤ 2 * ((cs.dropLast.length : ℚ) + 1) := by exact_mod_cast hlen
  have hf : -((m : ℚ) + 4) ≤ DirectedPacking.score m fin := by
    have hl := twoFinal_loss m (by omega) fin (hvalid.last hcs)
    have hsz : (fin.tile.chains : ℚ) ≤ 2 := by cases fin <;> norm_num [Chunk.tile]
    unfold DirectedPacking.score
    linarith
  have heval := DirectedPacking.score_sum m cs
  rw [hflatten] at heval
  have happ : (cs.map (DirectedPacking.score m)).sum =
      (cs.dropLast.map (DirectedPacking.score m)).sum + DirectedPacking.score m fin := by
    conv_lhs => rw [hsplit]
    simp
  rw [happ, score_sum_eq m hm] at heval
  have htotalQ : (((cs.dropLast.map (cost m e)).sum : ℤ) : ℚ) ≤
      (((cs.dropLast.map (iscore m)).sum : ℤ) : ℚ) + 4 := by exact_mod_cast htotal
  have hRQ : (0 : ℚ) < R := by exact_mod_cast hR
  have heQ : (0 : ℚ) ≤ e := Nat.cast_nonneg e
  have he2 : (e : ℚ) ≤ 2 := by exact_mod_cast he
  have hpay : (e : ℚ) / (2 * R) * ls.length ≤
      (((cs.dropLast.map (cost m e)).sum : ℤ) : ℚ) + e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hlenQ heQ]
  have hq : (0 : ℚ) ≤ (e : ℚ) / (2 * R) := by positivity
  dsimp [priceP, priceT, DirectedPacking.priceT] at *
  linarith

open SuperpermutationLowerBound in
theorem actual_packing (m e R : ℕ) (hm : 4 ≤ m) (he : e ≤ 2) (hem : e + 3 ≤ m)
    (hepos : 0 < e) (hR : 0 < R) (hord : starMap m (by omega) ^ R = 1) :
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+2+1) (by omega)
      (priceP m) (priceT m e R) := by
  intro P hP segment
  change ChainPacking (3*m+2-2) (priceP m) (priceT m e R) segment.deficitString
  have hn : 7 ≤ 3*m+2 := by omega
  obtain ⟨hs1, hs2⟩ := sizes m hm
  have havoid := actual_periodic_pair_avoidance (3*m+2) hn P hP segment
    (twoMax m - 1) (twoThreshold m - 2) R (by omega) (by omega) hR hord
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
  have hs : 2 * (ls.sum : ℚ) ≤ 2 * priceP m + priceT m e R * ((ls.length : ℚ)-1) := by
    by_cases hl : 2 ≤ ls.length
    · have hb := chain_bound_of_basic (by omega : 1 ≤ twoMax m+1) hreal hpos hbasic hl
      simp only [Nat.add_sub_cancel] at hb
      exact sum_repeat m e R hm he hem hepos hR segment hreal havoid hb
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
      dsimp [priceP]
      have hh := twoMean_max m (by omega)
      linarith
  dsimp [ls] at hs
  rw [chainLengths_sum, chainLengths_length] at hs
  push_cast at hs
  simpa only [show 3*m+2-2-2 = 3*m-2 by omega, add_sub_cancel_right] using hs

theorem admissible_repeat (m e R : ℕ) (hm : 4 ≤ m) (he : e ≤ 2) (hR : 0 < R) :
    SuperpermutationLowerBound.ChainReturns.Admissible (3*m+2) (priceP m) (priceT m e R) := by
  have hmQ : (4 : ℚ) ≤ m := by exact_mod_cast hm
  have hv : ((twoThreshold m : ℕ) : ℚ) = 2*(m:ℚ)*(m+1) := by simp [twoThreshold]
  have hmean := twoMean_threshold m (by omega)
  have hh : (0 : ℚ) ≤ (m:ℚ) * ((m:ℚ)-4) := mul_nonneg (by linarith) (by linarith)
  have hmu : 10 * (m : ℚ) ≤ twoMean m := by nlinarith
  have hq : (e : ℚ) / (2 * R) ≤ 1 := by
    have hRQ : (1 : ℚ) ≤ R := by exact_mod_cast hR
    have he2 : (e : ℚ) ≤ 2 := by exact_mod_cast he
    rw [div_le_one (by positivity)]
    linarith
  have ht0 : 2 * twoMean m - 2 ≤ priceT m e R := by dsimp [priceT]; linarith
  have hp : priceP m = twoMean m + ((m : ℚ) + 9)/2 := rfl
  have ht : 0 < priceT m e R := by linarith
  refine ⟨by omega, by linarith, by linarith, ht, ?_⟩
  have hscale : (10 : ℚ) ≤ ((3*m+2 : ℕ) : ℚ)-4 := by
    push_cast
    linarith
  have hmult := mul_le_mul_of_nonneg_left hscale (le_of_lt ht)
  linarith

theorem word_lower_repeat (m e R : ℕ) (hm : 4 ≤ m) (he : e ≤ 2) (hem : e + 3 ≤ m)
    (hepos : 0 < e) (hR : 0 < R) (hord : starMap m (by omega) ^ R = 1)
    (w : Almanac.Word (3*m+2+1)) (hw : Almanac.IsSuperpermutation (3*m+2+1) w) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+2+1) (priceP m) (priceT m e R)
      ≤ w.length := by
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by omega)
  · simpa only [Nat.add_sub_cancel] using admissible_repeat m e R hm he hR
  · exact actual_packing m e R hm he hem hepos hR hord
  · intro p hl hp
    obtain ⟨u,v,he⟩ := hw p hp hl
    exact ⟨u,v,he.symm⟩

end RepeatPacking
#print axioms RepeatPacking.word_lower_repeat
