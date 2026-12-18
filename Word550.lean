import Word549
import Chart550
namespace Word550
set_option maxHeartbeats 1000000
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open PaidMotif Group530 Ledger549
open Word549
theorem paid_admissible (m R L : ℕ) (hm : 6≤m) (hR : 6≤R) (hL : 2≤L) :
    SuperpermutationLowerBound.ChainReturns.Admissible (3*m+1-1)
      (Word549.priceP (2*m-1) R (2*L)) (Word549.priceT (2*m-1) R (2*L)) := by
  let b := 2*m-1
  let r := 2*L
  obtain ⟨hp,hp',ht,hs⟩ := params_bounds b R r hR (by dsimp [r]; omega)
  have hb : (7:ℚ) ≤ b := by exact_mod_cast (show 7≤b by dsimp [b]; omega)
  have ht' : 0<Word549.priceT b R r := by linarith
  have hS : (8:ℚ) ≤ ((3*m+1-1:ℕ):ℚ)-4 := by
    rw [Nat.add_sub_cancel]; push_cast
    have hm' : (4:ℚ) ≤ m := by exact_mod_cast (show 4≤m by omega)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hS (le_of_lt ht')
  exact ⟨by omega, by linarith, by linarith, ht', by linarith⟩

theorem chain_sum_paid (m R L : ℕ) (hm : 6≤m) (hR : 6≤R) (hL : 2≤L)
    (hdiv : 3*m ∣ 9*L)
    (hpair : GeneralAlt.Both m R) (hpower : Word530.PairPower m R)
    {hk : 7≤3*m+1} {p : OverlapPath (3*m+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (hreal : RealizesChains (3*m-2) ls segment.deficitString)
    (hne : ls ≠ []) (hpos : ∀ x∈ls, 1≤x) :
    2*(ls.sum:ℚ) ≤ 2*Word549.priceP (2*m-1) R (2*L) +
      Word549.priceT (2*m-1) R (2*L)*((ls.length:ℚ)-1) := by
  have H := actual_segment_returnAvoidance (by omega : 7≤3*m) segment
  have hp' : period (3*m) = 2*m := by simp [period]
  have hpb := chain_bound_of_pure hreal H.basic.pure
  rw [hp'] at hpb
  let b := 2*m-1
  let r := 2*L
  obtain ⟨hprice,_,_,hprices⟩ := params_bounds b R r hR (by dsimp [r]; omega)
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
      have hcap : ¬ CellFactor (3*m-2)
          (repeatedCells (cells b (R-1)) r) segment.deficitString := by
        apply actual_identity_cell_avoidance (3*m) (by omega) p hp segment
        · exact repeatedCells_ne_nil (cells_ne_nil _ _) (by dsimp [r]; omega)
        · rw [repeatedCells_normalization]
          exact Chart550.shorter_chart hm (by omega) hdiv (hpower (by omega))
      have Hcount := paid_chain_count b R r (3*m) (by dsimp [b]; omega) hR
        (by dsimp [r]; omega) hfl hreal hcap he hpost
        (fun x hx => ⟨hpos x hx,hb x hx⟩) ht HH
      have hp := weighted_defect_payment (b:=b) (by dsimp [b]; omega)
        ls (fun x hx => ⟨hpos x hx,hb x hx⟩) ht
      exact from_count b R r hR (by dsimp [r]; omega) ls hthree hb (by omega) Hcount
    · have hlen : ls.length = 2 := by omega
      have hmass := sum_add_chain_deficits b ls hb
      have hq : (ls.sum:ℚ) ≤ 2*(b:ℚ) := by
        have hn : ls.sum ≤ 2*b := by rw [hlen] at hmass; omega
        exact_mod_cast hn
      rw [hlen]
      change 2*(ls.sum:ℚ) ≤ 2*Word549.priceP b R r + Word549.priceT b R r*((2:ℚ)-1)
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

theorem packing_paid (m R L : ℕ) (hm : 6≤m) (hR : 6≤R) (hL : 2≤L)
    (hdiv : 3*m ∣ 9*L)
    (hpair : GeneralAlt.Both m R) (hpower : Word530.PairPower m R) :
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+1) (by omega)
      (Word549.priceP (2*m-1) R (2*L)) (Word549.priceT (2*m-1) R (2*L)) := by
  intro P hP segment
  change ChainPacking (3*m-2) (Word549.priceP (2*m-1) R (2*L)) (Word549.priceT (2*m-1) R (2*L)) segment.deficitString
  intro gaps hg before after hd
  have hrz := realizes_chainLengths (by omega : 3≤3*m-2) hg hd
  have H := chain_sum_paid m R L hm hR hL hdiv hpair hpower segment hrz
    (chainLengthsFrom_nonempty (3*m-2) 1 gaps) (chainLengths_positive (3*m-2) gaps)
  rw [chainLengths_sum,chainLengths_length] at H
  push_cast at H
  linarith

theorem actual_paid_word (m R L : ℕ) (hm : 6≤m) (hR : 6≤R) (hL : 2≤L)
    (hdiv : 3*m ∣ 9*L)
    (hpair : GeneralAlt.Both m R) (hpower : Word530.PairPower m R)
    (w : Almanac.Word (3*m+1)) (hw : Almanac.IsSuperpermutation (3*m+1) w) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+1)
      (Word549.priceP (2*m-1) R (2*L)) (Word549.priceT (2*m-1) R (2*L)) ≤ w.length := by
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by omega)
  · exact paid_admissible m R L hm hR hL
  · exact packing_paid m R L hm hR hL hdiv hpair hpower
  · intro p hl hp
    obtain ⟨u,v,h⟩ := hw p hp hl
    exact ⟨u,v,h.symm⟩



theorem word_general (m L : ℕ) (hm : 6≤m) (hL : 2≤L) (hdiv : 3*m ∣ 9*L)
    (w : Almanac.Word (3*m+1)) (hw : Almanac.IsSuperpermutation (3*m+1) w) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+1)
      (Word549.priceP (2*m-1) (GeneralAlt.publicReturn m) (2*L))
      (Word549.priceT (2*m-1) (GeneralAlt.publicReturn m) (2*L)) ≤ w.length :=
  actual_paid_word m _ L hm (radius_ge_six m hm) hL hdiv (GeneralAlt.public_both m (by omega))
    (Public530.power m (by omega)) w hw
#print axioms word_general
end Word550
