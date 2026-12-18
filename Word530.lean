import Ledger530
import PaidBranchFinish
namespace Word530
set_option maxHeartbeats 1000000
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open PaidMotif Group530
def C (R : ℕ) : ℚ := (2*R-3:ℕ)
def priceP (b R : ℕ) : ℚ := b+3/2+5/(2*C R)
def priceT (b R : ℕ) : ℚ := 2*(b:ℚ)-1-1/C R

def PairPower (m R : ℕ) : Prop :=
    ∀ hn : 7≤3*m, (cellNormalization (3*m) hn (completedPair (2*m-2) (2*m-1)))^R=1

theorem params_bounds (b R : ℕ) (hR : 4≤R) :
    (b:ℚ)+1 ≤ priceP b R ∧ priceP b R ≤ (b:ℚ)+2 ∧
    2*(b:ℚ)-2 ≤ priceT b R ∧ 4*(b:ℚ) ≤ 2*priceP b R+priceT b R := by
  have hc : 5 ≤ C R := by unfold C; exact_mod_cast (show 5≤2*R-3 by omega)
  have h1 : 0 ≤ 1 / C R := by positivity
  have h2 : 1 / C R ≤ 1/5 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h3 : 5 / (2*C R) = (5/2)*(1/C R) := by field_simp <;> ring
  simp only [priceP,priceT,h3]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem from_count (b R : ℕ) (hR : 4≤R)
    (ls : List ℕ) (hq : 3≤ls.length) (hbound : ∀ x∈ls, x≤b)
    (hn : ls.length-3≤2*lossMass b ls)
    (h : ((ls.length-2:ℕ):ℚ) ≤
      C R*((2*lossMass b ls-(ls.length-3)+1 : ℕ):ℚ)+4) :
    2*(ls.sum : ℚ) ≤ 2*priceP b R + priceT b R*((ls.length:ℚ)-1) := by
  have hm := sum_add_chain_deficits b ls hbound
  have hmQ : (ls.sum:ℚ)+ (lossMass b ls:ℚ) = (b:ℚ)*ls.length := by exact_mod_cast hm
  have hc : 0<C R := by unfold C; exact_mod_cast (show 0<2*R-3 by omega)
  rw [Nat.cast_sub (show 2≤ls.length by omega),Nat.cast_add,
    Nat.cast_sub hn,Nat.cast_sub hq] at h
  push_cast at h
  apply le_of_mul_le_mul_left _ hc
  have heq : C R * (2*priceP b R + priceT b R*((ls.length:ℚ)-1)) =
      C R*(2*(b:ℚ)-1)*(ls.length:ℚ) - (ls.length:ℚ) +
        4*C R + 6 := by
    unfold priceP priceT
    field_simp [ne_of_gt hc]
    <;> ring
  rw [heq]
  nlinarith only [h,hmQ,congrArg (fun x : ℚ => 2*C R*x) hmQ]
theorem paid_admissible (m R : ℕ) (hm : 4≤m) (hR : 4≤R) :
    SuperpermutationLowerBound.ChainReturns.Admissible (3*m+1-1)
      (priceP (2*m-1) R) (priceT (2*m-1) R) := by
  let b := 2*m-1
  obtain ⟨hp,hp',ht,hs⟩ := params_bounds b R hR
  have hb : (7:ℚ) ≤ b := by exact_mod_cast (show 7≤b by dsimp [b]; omega)
  have ht' : 0<priceT b R := by linarith
  have hS : (8:ℚ) ≤ ((3*m+1-1:ℕ):ℚ)-4 := by
    rw [Nat.add_sub_cancel]; push_cast
    have hm' : (4:ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have hmul := mul_le_mul_of_nonneg_left hS (le_of_lt ht')
  exact ⟨by omega, by linarith, by linarith, ht', by linarith⟩

theorem chain_sum_paid (m R : ℕ) (hm : 4≤m) (hR : 4≤R)
    (hpair : GeneralAlt.Both m R) (hpower : PairPower m R)
    {hk : 7≤3*m+1} {p : OverlapPath (3*m+1)} {hp : IsBlockAligned p}
    (segment : BlockAlignedLightSegment hk p hp) {ls : List ℕ}
    (hreal : RealizesChains (3*m-2) ls segment.deficitString)
    (hne : ls ≠ []) (hpos : ∀ x∈ls, 1≤x) :
    2*(ls.sum:ℚ) ≤ 2*priceP (2*m-1) R +
      priceT (2*m-1) R*((ls.length:ℚ)-1) := by
  have H := actual_segment_returnAvoidance (by omega : 7≤3*m) segment
  have hp' : period (3*m) = 2*m := by simp [period]
  have hpb := chain_bound_of_pure hreal H.basic.pure
  rw [hp'] at hpb
  let b := 2*m-1
  obtain ⟨hprice,_,_,hprices⟩ := params_bounds b R hR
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
        exact Flank530.actual_flanks hm (by omega) (L:=b-1) (K:=b-1)
          (by dsimp [b]; omega) (by dsimp [b]; omega) (by dsimp [b]; omega)
          (hpower (by omega)) segment hreal h
      have Hcount := Ledger530.paid_chain_count b R (by dsimp [b]; omega) hR hfl
        he hpost (fun x hx => ⟨hpos x hx,hb x hx⟩) ht HH
      have hp := weighted_defect_payment (b:=b) (by dsimp [b]; omega)
        ls (fun x hx => ⟨hpos x hx,hb x hx⟩) ht
      exact from_count b R hR ls hthree hb (by omega) Hcount
    · have hlen : ls.length = 2 := by omega
      have hmass := sum_add_chain_deficits b ls hb
      have hq : (ls.sum:ℚ) ≤ 2*(b:ℚ) := by
        have hn : ls.sum ≤ 2*b := by rw [hlen] at hmass; omega
        exact_mod_cast hn
      rw [hlen]
      change 2*(ls.sum:ℚ) ≤ 2*priceP b R + priceT b R*((2:ℚ)-1)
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

theorem packing_paid (m R : ℕ) (hm : 4≤m) (hR : 4≤R)
    (hpair : GeneralAlt.Both m R) (hpower : PairPower m R) :
    SuperpermutationLowerBound.ChainReturns.ActualPacking (3*m+1) (by omega)
      (priceP (2*m-1) R) (priceT (2*m-1) R) := by
  intro P hP segment
  change ChainPacking (3*m-2) (priceP (2*m-1) R) (priceT (2*m-1) R) segment.deficitString
  intro gaps hg before after hd
  have hrz := realizes_chainLengths (by omega : 3≤3*m-2) hg hd
  have H := chain_sum_paid m R hm hR hpair hpower segment hrz
    (chainLengthsFrom_nonempty (3*m-2) 1 gaps) (chainLengths_positive (3*m-2) gaps)
  rw [chainLengths_sum,chainLengths_length] at H
  push_cast at H
  linarith

theorem actual_paid_word (m R : ℕ) (hm : 4≤m) (hR : 4≤R)
    (hpair : GeneralAlt.Both m R) (hpower : PairPower m R)
    (w : Almanac.Word (3*m+1)) (hw : Almanac.IsSuperpermutation (3*m+1) w) :
    SuperpermutationLowerBound.ChainReturns.bound (3*m+1)
      (priceP (2*m-1) R) (priceT (2*m-1) R) ≤ w.length := by
  apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by omega)
  · exact paid_admissible m R hm hR
  · exact packing_paid m R hm hR hpair hpower
  · intro p hl hp
    obtain ⟨u,v,h⟩ := hw p hp hl
    exact ⟨u,v,h.symm⟩


#print axioms actual_paid_word
end Word530
