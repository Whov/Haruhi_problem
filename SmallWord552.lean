import SmallLedger552
import PaidBranchFinish
import Public530
namespace SmallWord552
set_option maxHeartbeats 1000000
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open PaidMotif Group530 SmallLedger552 Endpoints552
def priceP (b R r : ℕ) : ℚ := b+3/2+(endpointLoss r+1)/(2*width R r)
def priceT (b R r : ℕ) : ℚ := 2*(b:ℚ)-1-1/width R r

def HasCap (m R r : ℕ) : Prop :=
  ∀ {hk : 7≤3*m+1} {p : OverlapPath (3*m+1)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp),
      ¬ CellFactor (3*m-2) (repeatedCells (cells (2*m-1) (R-1)) r) seg.deficitString

theorem params_bounds (b R r : ℕ) (hR : 6≤R) (hr : 2≤r)
    (hcost : endpointLoss r+1≤width R r) :
    (b:ℚ)+1 ≤ priceP b R r ∧ priceP b R r ≤ (b:ℚ)+2 ∧
    2*(b:ℚ)-2 ≤ priceT b R r ∧ 4*(b:ℚ) ≤ 2*priceP b R r+priceT b R r := by
  have hc : 8≤width R r := width_ge R r hR hr
  have hc0 : 0<width R r := by linarith
  have hE := (endpoint_bounds r hr).1
  have h1 : 0≤(endpointLoss r+1)/(2*width R r) := by positivity
  have h2 : (endpointLoss r+1)/(2*width R r)≤1/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have ht : 1/width R r≤1 := (div_le_one hc0).mpr (by linarith)
  have he : 2*((endpointLoss r+1)/(2*width R r))-1/width R r = endpointLoss r/width R r := by
    field_simp [hc0.ne']
    <;> ring
  have hE' : 0≤endpointLoss r/width R r := div_nonneg hE hc0.le
  unfold priceP priceT
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem from_count (b R r : ℕ) (hR : 6≤R) (hr : 2≤r)
    (ls : List ℕ) (hq : 3≤ls.length) (hbound : ∀ x∈ls, x≤b)
    (hn : ls.length-3≤2*lossMass b ls)
    (h : ((ls.length-2:ℕ):ℚ) ≤
      width R r*((2*lossMass b ls-(ls.length-3)+1 : ℕ):ℚ)+endpointLoss r) :
    2*(ls.sum : ℚ) ≤ 2*priceP b R r + priceT b R r*((ls.length:ℚ)-1) := by
  have hm := sum_add_chain_deficits b ls hbound
  have hmQ : (ls.sum:ℚ)+ (lossMass b ls:ℚ) = (b:ℚ)*ls.length := by exact_mod_cast hm
  have hc : 0<width R r := lt_of_lt_of_le (by norm_num) (width_ge R r hR hr)
  rw [Nat.cast_sub (show 2≤ls.length by omega),Nat.cast_add,
    Nat.cast_sub hn,Nat.cast_sub hq] at h
  push_cast at h
  apply le_of_mul_le_mul_left _ hc
  have heq : width R r * (2*priceP b R r + priceT b R r*((ls.length:ℚ)-1)) =
      width R r*(2*(b:ℚ)-1)*(ls.length:ℚ) - (ls.length:ℚ) +
        4*width R r + (endpointLoss r+2) := by
    unfold priceP priceT
    field_simp [ne_of_gt hc]
    <;> ring
  rw [heq]
  nlinarith only [h,hmQ,congrArg (fun x : ℚ => 2*width R r*x) hmQ]
theorem paid_admissible (m R r : ℕ) (hm : 6≤m) (hR : 6≤R) (hr : 2≤r)
    (hcost : endpointLoss r+1≤width R r) :
    SuperpermutationLowerBound.ChainReturns.Admissible (3*m+1-1)
      (priceP (2*m-1) R r) (priceT (2*m-1) R r) := by
  let b := 2*m-1
  obtain ⟨hp,hp',ht,hs⟩ := params_bounds b R r hR hr hcost
  have hb : (7:ℚ) ≤ b := by exact_mod_cast (show 7≤b by dsimp [b]; omega)
  have ht' : 0<priceT b R r := by linarith
  have hS : (8:ℚ) ≤ ((3*m+1-1:ℕ):ℚ)-4 := by
    rw [Nat.add_sub_cancel]; push_cast
    have hm' : (4:ℚ) ≤ m := by exact_mod_cast (show 4≤m by omega)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hS (le_of_lt ht')
  exact ⟨by omega, by linarith, by linarith, ht', by linarith⟩

theorem chain_sum_paid (m R r : ℕ) (hm : 6≤m) (hR : 6≤R) (hr : 2≤r)
    (hcost : endpointLoss r+1≤width R r)
    (hpair : GeneralAlt.Both m R) (hpower : Word530.PairPower m R)
    (hgeom : HasCap m R r)
    {hk : 7≤3*m+1} {p : OverlapPath (3*m+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (hreal : RealizesChains (3*m-2) ls segment.deficitString)
    (hne : ls ≠ []) (hpos : ∀ x∈ls, 1≤x) :
    2*(ls.sum:ℚ) ≤ 2*priceP (2*m-1) R r +
      priceT (2*m-1) R r*((ls.length:ℚ)-1) := by
  have H := actual_segment_returnAvoidance (by omega : 7≤3*m) segment
  have hp' : period (3*m) = 2*m := by simp [period]
  have hpb := chain_bound_of_pure hreal H.basic.pure
  rw [hp'] at hpb
  let b := 2*m-1
  obtain ⟨hprice,_,_,hprices⟩ := params_bounds b R r hR hr hcost
  by_cases htwo : 2≤ls.length
  · have hb := chain_bound_of_basic (by rw [hp']; omega) hreal hpos H.basic htwo
    rw [hp'] at hb
    by_cases hthree : 3≤ls.length
    · have ht := fourChainTrap_of_universal hreal (H.residueZero (by omega))
      rw [hp'] at ht
      have HH : BoundedAlternation (2*R-1) (interiorLosses b ls) := by
        obtain ⟨h₁,h₂⟩ := hpair segment
        exact GeneralAlt.interiorCut (by omega) (by dsimp [b]; omega) hb hreal
          (by simpa [b,show 2*m-1-1=2*m-2 by omega] using h₁)
          (by simpa [b,show 2*m-1-1=2*m-2 by omega] using h₂)
      obtain ⟨pre,post,hpost,he⟩ := interior_decomp ls hthree
      have hfl : NoFlank b R ls := by
        intro l r h
        exact Flank530.actual_flanks (by omega) (by omega) (L:=b-1) (K:=b-1)
          (by dsimp [b]; omega) (by dsimp [b]; omega) (by dsimp [b]; omega)
          (hpower (by omega)) segment hreal h
      have Hcount := paid_chain_count b R r (3*m) (by dsimp [b]; omega) hR
        hr hcost hfl hreal (hgeom segment) he hpost
        (fun x hx => ⟨hpos x hx,hb x hx⟩) ht HH
      have hp := weighted_defect_payment (b:=b) (by dsimp [b]; omega)
        ls (fun x hx => ⟨hpos x hx,hb x hx⟩) ht
      exact from_count b R r hR hr ls hthree hb (by omega) Hcount
    · have hlen : ls.length = 2 := by omega
      have hmass := sum_add_chain_deficits b ls hb
      have hq : (ls.sum:ℚ) ≤ 2*(b:ℚ) := by
        have hn : ls.sum ≤ 2*b := by rw [hlen] at hmass; omega
        exact_mod_cast hn
      rw [hlen]
      change 2*(ls.sum:ℚ) ≤ 2*priceP b R r + priceT b R r*((2:ℚ)-1)
      rw [show (2:ℚ)-1=1 by norm_num,mul_one]
      linarith only [hq,hprices]
  · have hlen : ls.length = 1 := by
      have := List.length_pos_iff.mpr hne
      omega
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hlen
    have hx : (x:ℚ) ≤ (b:ℚ)+1 := by
      have hh := hpb x (by simp)
      exact_mod_cast (show x≤b+1 by dsimp [b]; omega)
    simp only [List.sum_singleton,List.length_cons,List.length_nil,Nat.zero_add,
      Nat.cast_one,sub_self,mul_zero,add_zero]
    linarith

theorem packing_paid (m R r : ℕ) (hm : 6≤m) (hR : 6≤R) (hr : 2≤r)
    (hcost : endpointLoss r+1≤width R r)
    (hpair : GeneralAlt.Both m R) (hpower : Word530.PairPower m R)
    (hgeom : HasCap m R r) :
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+1) (by omega)
      (priceP (2*m-1) R r) (priceT (2*m-1) R r) := by
  intro P hP segment
  change ChainPacking (3*m-2) (priceP (2*m-1) R r) (priceT (2*m-1) R r) segment.deficitString
  intro gaps hg before after hd
  have hrz := realizes_chainLengths (by omega : 3≤3*m-2) hg hd
  have H := chain_sum_paid m R r hm hR hr hcost hpair hpower hgeom segment hrz
    (chainLengthsFrom_nonempty (3*m-2) 1 gaps) (chainLengths_positive (3*m-2) gaps)
  rw [chainLengths_sum,chainLengths_length] at H
  push_cast at H
  linarith

theorem actual_paid_word (m R r : ℕ) (hm : 6≤m) (hR : 6≤R) (hr : 2≤r)
    (hcost : endpointLoss r+1≤width R r)
    (hpair : GeneralAlt.Both m R) (hpower : Word530.PairPower m R)
    (hgeom : HasCap m R r)
    (w : Almanac.Word (3*m+1)) (hw : Almanac.IsSuperpermutation (3*m+1) w) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+1)
      (priceP (2*m-1) R r) (priceT (2*m-1) R r) ≤ w.length := by
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by omega)
  · exact paid_admissible m R r hm hR hr hcost
  · exact packing_paid m R r hm hR hr hcost hpair hpower hgeom
  · intro p hl hp
    obtain ⟨u,v,h⟩ := hw p hp hl
    exact ⟨u,v,h.symm⟩


theorem word (m r : ℕ) (hm : 6≤m) (hr : 2≤r)
    (hR : 6≤GeneralAlt.publicReturn m) (hcost : endpointLoss r+1≤width (GeneralAlt.publicReturn m) r)
    (hgeom : HasCap m (GeneralAlt.publicReturn m) r)
    (w : Almanac.Word (3*m+1)) (hw : Almanac.IsSuperpermutation (3*m+1) w) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+1)
      (priceP (2*m-1) (GeneralAlt.publicReturn m) r)
      (priceT (2*m-1) (GeneralAlt.publicReturn m) r) ≤ w.length :=
  actual_paid_word m _ r hm hR hr hcost (GeneralAlt.public_both m (by omega))
    (Public530.power m (by omega)) hgeom w hw

#print axioms word
end SmallWord552
