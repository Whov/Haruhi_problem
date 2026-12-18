import DirectedPacking
import pairs.CompletedFactors
import TileLedger526
import WordPrice525
namespace DirectedLedger526
open _root_.ChainReturns SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open DirectedPacking

def liftTile : Chunk → PriceClass525.Tile
  | .pair x y => .pair x y
  | .single x => .single x

theorem liftQ (m : ℕ) : PriceClass525.Q m=twoThreshold m := rfl
theorem liftM (m : ℕ) : PriceClass525.M m=twoMax m := by
  unfold PriceClass525.M PriceClass525.Q twoMax; ring

theorem lift_interior (m : ℕ) (t : Chunk) (h : TwoInterior m t) :
    PriceClass525.interior m (liftTile t) := by
  cases t <;> simpa [PriceClass525.interior,liftTile,liftM,liftQ,TwoInterior] using h

theorem lift_score (m : ℕ) (hm : 4≤m) (t : Chunk) :
    (PriceClass525.score m (liftTile t):ℚ)=score m t := by
  have hQ : 2≤twoThreshold m := by unfold twoThreshold; nlinarith
  have he := twoMean_twice m
  have he' : 2*twoMean m = (twoMax m:ℚ)+(twoThreshold m:ℚ)-2 := by
    unfold twoMean
    rw [Nat.cast_sub hQ]; ring
  cases t <;> simp only [PriceClass525.score,liftTile,liftM,liftQ,Int.cast_sub,
    Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
    score,Chunk.tile,Tile.loss,Nat.cast_one,Nat.cast_ofNat] <;> linarith

theorem lift_scores (m : ℕ) (hm : 4≤m) (cs : List Chunk) :
    (((cs.map (PriceClass525.score m ∘ liftTile)).sum : ℤ):ℚ) = (cs.map (score m)).sum := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,Function.comp_apply,ih,lift_score m hm x]

theorem chunks_le (cs : List Chunk) : ((cs.map Chunk.chains).flatten).length ≤ 2*cs.length := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
    cases x <;> simp only [Chunk.chains,List.length_cons,List.length_nil] <;> omega

theorem lift_inj : Function.Injective liftTile := by
  intro x y e
  cases x <;> cases y <;> simp_all [liftTile]

theorem lift_cap (m r : ℕ) {cs : List Chunk}
    (h : ∀ pre post, cs ≠ pre ++ List.replicate r (.pair (twoMax m-1) (twoThreshold m-2)) ++ post) :
    TileLedger526.cap m r (cs.map liftTile) := by
  intro pre post he
  obtain ⟨xs,ys,hc,hpx,ht⟩ := List.map_eq_append_iff.mp (show cs.map liftTile =
      pre ++ (List.replicate r (PriceClass525.A m) ++ post) by simpa [List.append_assoc] using he)
  obtain ⟨u,v,hy,hu,hv⟩ := List.map_eq_append_iff.mp ht
  have hea : u = List.replicate r (.pair (twoMax m-1) (twoThreshold m-2)) := by
    apply (List.map_injective_iff.mpr lift_inj)
    rw [hu,List.map_replicate]
    simp [PriceClass525.A,liftTile,liftQ,liftM]
  apply h xs v
  simp [hc,hy,hea,List.append_assoc]

theorem end_eq (t : Chunk) :
    ∃ pre, t.chains = pre ++ [PriceClass525.endChain (liftTile t)] := by
  cases t with
  | single x => exact ⟨[],rfl⟩
  | pair x y => exact ⟨[x],rfl⟩

theorem source_long (m : ℕ) (hm : 4≤m) (x : Chunk) (hi : TwoInterior m x) :
    ((PriceClass525.score m (liftTile x)≤2) ∨
      (PriceClass525.potential (PriceClass525.classify m (liftTile x)) ≠ 0)) →
    m+2≤PriceClass525.endChain (liftTile x) := by
  intro h
  rcases h with h|h
  · exact PriceClass525.maximal_right_has_long_tail hm (lift_interior m x hi) h
  have hq := PriceClass525.qlarge hm
  unfold PriceClass525.classify at h
  split_ifs at h with hz ha hs hb hC
  · rw [hz]; simp [PriceClass525.Z,PriceClass525.endChain]; omega
  · rw [ha]; simp [PriceClass525.A,PriceClass525.endChain]; omega
  · rw [hs]; simp [PriceClass525.S,PriceClass525.endChain]; omega
  all_goals exact False.elim (h rfl)

theorem target_max (m : ℕ) (hm : 4≤m) (t : Chunk)
    (ht : PriceClass525.classify m (liftTile t)=.Z ∨
          PriceClass525.classify m (liftTile t)=.B) :
    ∃ b, t.chains=[twoMax m,b] ∧ m+2≤b := by
  have hq := PriceClass525.qlarge hm
  rw [liftQ] at hq
  rcases ht with ht|ht
  · unfold PriceClass525.classify at ht
    split_ifs at ht with hz <;> try contradiction
    have h := lift_inj (show liftTile t = liftTile (.pair (twoMax m) (twoThreshold m-2)) by
      simpa [PriceClass525.Z,liftTile,liftM,liftQ] using hz)
    subst t
    exact ⟨_,rfl,by omega⟩
  · unfold PriceClass525.classify at ht
    split_ifs at ht with hz ha hs hb <;> try contradiction
    have h := lift_inj (show liftTile t = liftTile (.pair (twoMax m) (twoThreshold m-3)) by
      simpa [PriceClass525.B,liftTile,liftM,liftQ] using hb)
    subst t
    exact ⟨_,rfl,by omega⟩

theorem actual_forbidden (m : ℕ) (hm : 4≤m)
    {hk : 7 ≤ 3*m+2+1} {p : OverlapPath (3*m+2+1)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains (3*m+2-2) ls seg.deficitString)
    {cs tail : List Chunk} (hf : ((cs++tail).map Chunk.chains).flatten=ls)
    (hi : ∀ t∈cs, TwoInterior m t) :
    TileLedger526.forbidden m (cs.map liftTile) := by
  intro pre x y post he ht
  have ea : cs.map liftTile=pre++([x,y]++post) := by simpa using he
  obtain ⟨u,v,hcs,hu,hv⟩ := List.map_eq_append_iff.mp ea
  obtain ⟨w,z,hv',hw,hz⟩ := List.map_eq_append_iff.mp hv
  have hw' : ∃ a b, w=[a,b] ∧ liftTile a=x ∧ liftTile b=y := by
    cases w with
    | nil => simp at hw
    | cons a as =>
      cases as with
      | nil => simp at hw
      | cons b bs =>
        have hh : liftTile a=x ∧ liftTile b=y ∧ bs=[] := by simpa using hw
        exact ⟨a,b,by simp [hh.2.2],hh.1,hh.2.1⟩
  obtain ⟨a,b,rfl,ha,hb⟩ := hw'
  subst x; subst y
  have hi' : TwoInterior m a := hi a (by simp [hcs,hv'])
  obtain ⟨preA,hA⟩ := end_eq a
  obtain ⟨lastB,hB,hB'⟩ := target_max m hm b ht
  have exclude (hA' : m+2≤PriceClass525.endChain (liftTile a)) : False := by
    apply actual_directed_chain_triple m (by omega) seg H hA' hB'
      (pre := (u.map Chunk.chains).flatten ++ preA)
      (post := ((z++tail).map Chunk.chains).flatten)
    rw [← hf,hcs,hv']
    simp [hA,hB,List.append_assoc]
  refine ⟨?_,?_⟩
  · by_contra! hb'
    exact exclude (source_long m hm a hi' (Or.inl hb'))
  · by_contra hb'
    exact exclude (source_long m hm a hi' (Or.inr hb'))

def aWord (m r : ℕ) := repeatedCells (completedPair (twoMax m-1) (twoThreshold m-2)) r

def HasCap (m r : ℕ) : Prop :=
    ∀ {hk : 7≤3*m+2+1} {p : OverlapPath (3*m+2+1)} {hp : IsBlockAligned p}
      (seg : BlockAlignedLightSegment hk p hp),
      ¬CellFactor (3*m+2-2) (aWord m r) seg.deficitString

theorem actual_cap (m r : ℕ) (hr : 1≤r)
    {hk : 7 ≤ 3*m+2+1} {p : OverlapPath (3*m+2+1)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains (3*m+2-2) ls seg.deficitString) (hcap : HasCap m r)
    {cs tail : List Chunk} (hf : ((cs++tail).map Chunk.chains).flatten=ls)
    (ht : tail ≠ []) :
    TileLedger526.cap m r (cs.map liftTile) := by
  apply lift_cap
  intro pre post he
  apply hcap seg
  apply H
  let K := List.replicate r (Chunk.pair (twoMax m-1) (twoThreshold m-2))
  have hn : K ≠ [] := by simpa [K] using (show r≠0 by omega)
  have hh := completed_chunk_factor hf hn
      (show post++tail≠[] by simp [ht]) (before:=pre) (by simp [he,K,List.append_assoc])
  simpa only [K,List.map_replicate,Chunk.chains,completed_replicate_pairs,aWord] using hh

noncomputable def newP (m : ℕ) := priceP m+1
noncomputable def newT (m r : ℕ) := priceT m-1/(2*((r:ℚ)+2))

theorem new_sum (m r : ℕ) (hm : 4≤m) (hr : 1≤r)
    {hk : 7 ≤ 3*m+2+1} {p : OverlapPath (3*m+2+1)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (H : RealizesChains (3*m+2-2) ls seg.deficitString) (hcap : HasCap m r)
    (hbound : ∀ x ∈ ls, x ≤ twoMax m)
    (hsucc : TwoSuccessors m ls) (hne : ls ≠ []) :
    2*(ls.sum:ℚ) ≤ 2*newP m + newT m r*((ls.length:ℚ)-1) := by
  let cs := greedyChunks (twoThreshold m) ls
  have hcs : cs ≠ [] := greedyChunks_ne_nil _ hne
  let fin := cs.getLast hcs
  let ys := cs.dropLast
  have hsplit : cs = ys ++ [fin] := (List.dropLast_concat_getLast hcs).symm
  have hvi := greedy_two_valid m ls hbound hsucc
  have hflat : (cs.map Chunk.chains).flatten = ls := greedyChunks_flatten _ _
  have hff : ((ys++[fin]).map Chunk.chains).flatten=ls := by rw [← hsplit,hflat]
  have hgeo := actual_forbidden m hm seg H hff hvi.interior
  have hcc := actual_cap m r hr seg H hcap hff (by simp)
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
  let D : ℚ := (r:ℚ)+2
  have hD : 1≤D := by dsimp [D]; linarith [show (0:ℚ)≤r by positivity]
  have hyp : (ys.length:ℚ)-1 ≤ D*((ys.map (score m)).sum+2)+(D-1) := by
    generalize hyt : ys.map liftTile = ts
    cases ts with
    | nil =>
      have ey : ys=[] := List.map_eq_nil_iff.mp hyt
      simp [ey]
      dsimp [D]; linarith [show (0:ℚ)≤r by positivity]
    | cons x xs =>
      rw [hyt] at hcc hgeo hi'
      have e := TileLedger526.ledger_bound m r hm hr x xs hi' hcc hgeo
      have ef := congrArg (fun ys => (ys.map (PriceClass525.score m)).sum) hyt
      rw [List.map_map] at ef
      have ef' : (ys.map (score m)).sum =
          (((PriceClass525.score m x+(xs.map (PriceClass525.score m)).sum):ℤ):ℚ) := by
        rw [← lift_scores m hm ys,ef]
        simp only [List.map_cons,List.sum_cons]
      have ee : (xs.length:ℚ) ≤ ((r:ℚ)+2) *
          ((((PriceClass525.score m x+(xs.map (PriceClass525.score m)).sum):ℤ):ℚ)+2)+((r:ℚ)+1) := by
        exact_mod_cast e
      have el := congrArg List.length hyt
      simp only [List.length_map,List.length_cons] at el
      have el' : (ys.length:ℚ)=(xs.length:ℚ)+1 := by exact_mod_cast el
      rw [el',ef']; dsimp [D]; linarith
  have hlc' : (ls.length:ℚ) ≤ 2*((ys.length:ℚ)+1) := by exact_mod_cast hlc
  have hh := WordPrice525.price_transfer m D (priceT m) ls.length ys.length
    ((ys.map (score m)).sum+2) ((ys.map (score m)).sum+score m fin) ls.sum
    hD hlc' hyp (by linarith) heval
  have heq : 2*newP m+newT m r*((ls.length:ℚ)-1) =
      (priceT m-1/(2*D))*ls.length+(m+8)+1/(2*D) := by
    dsimp [newP,newT,D,priceP,priceT]
    ring
  rw [heq]
  linarith [show (0:ℚ)≤1/(2*D) by dsimp [D]; positivity]

open SuperpermutationLowerBound in
theorem new_packing (m r : ℕ) (hm : 4 ≤ m) (hr : 1≤r) (hcap : HasCap m r) :
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+2+1) (by omega)
      (newP m) (newT m r) := by
  intro P hP segment
  change ChainPacking (3*m+2-2) (newP m) (newT m r) segment.deficitString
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
  have hs : 2 * (ls.sum : ℚ) ≤ 2 * newP m + newT m r * ((ls.length : ℚ)-1) := by
    by_cases hl : 2 ≤ ls.length
    · have hb := chain_bound_of_basic (by omega : 1 ≤ twoMax m+1) hreal hpos hbasic hl
      simp only [Nat.add_sub_cancel] at hb
      exact new_sum m r hm hr segment hreal hcap hb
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
      dsimp [newP,priceP]
      have hh := twoMean_max m (by omega)
      linarith
  dsimp [ls] at hs
  rw [chainLengths_sum, chainLengths_length] at hs
  push_cast at hs
  simpa only [show 3*m+2-2-2 = 3*m-2 by omega, add_sub_cancel_right] using hs

#print axioms new_packing
#print axioms new_sum
end DirectedLedger526
