import SuccessorPayment551
import CollisionExamples
import PaidBranchFinish
namespace Gate16_551
open PaidMotif SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open GeneralAlt.CollisionFormula
set_option maxRecDepth 180000
set_option maxHeartbeats 12000000

def headCells : List Bool := repeatedCells (cells 9 7) 6 ++ completedChains [8,9,8]

/-- The published slot equality already fits the short prefix of copy seven. -/
theorem hit : collision 8 headCells := by
  refine ⟨(⟨0, by decide⟩,1,1),(⟨677,by decide⟩,0,0),?_,?_,?_,?_⟩ <;> decide +kernel

theorem three {x : List ℕ} (hh : x.head?=some 8) (h3 : 3≤x.length)
    (h : Alternate 8 9 x ∨ Alternate 9 8 x) :
    ∃ tail, x=8::9::8::tail := by
  match x with
  | a::b::c::tail =>
    have ea : a=8 := by simpa using hh
    subst a
    rcases h with h | h
    · obtain ⟨_,hb,hc,_⟩ := h
      exact ⟨tail,by rw [hb,hc]⟩
    · have he : (8:ℕ)=9 := h.1
      omega
  | [] => simp at h3
  | [_] => simp at h3
  | [_,_] => simp at h3

/-- After six full linked pieces the next piece has at most two chains. -/
theorem guard {ls d pre post : List ℕ} {xs : List (List ℕ)}
    (hreal : RealizesChains 13 ls d) (hcap : ¬ CellFactor 13 headCells d)
    (he : ls = pre ++ xs.flatten ++ post) (hp : post ≠ [])
    (hjoin : Joined 9 xs)
    (halt : ∀ x ∈ xs, Alternate 8 9 x ∨ Alternate 9 8 x) :
    ∀ left right y, xs.map List.length = left ++ List.replicate 6 13 ++ y::right → y≤2 := by
  intro left right y heq
  by_contra! hy
  have e : xs.map List.length = left ++ (List.replicate 6 13 ++ y::right) := by
    simpa only [List.append_assoc] using heq
  obtain ⟨preXs, rest, hs, hleft, hrest⟩ := List.map_eq_append_iff.mp e
  obtain ⟨mid, postXs, hrst, hmid, hright⟩ := List.map_eq_append_iff.mp hrest
  cases postXs with
  | nil => simp at hright
  | cons x after =>
    have hsplit : xs = preXs ++ mid ++ x::after := by simp [hs,hrst,List.append_assoc]
    have hlen : mid.length=6 := by simpa using congrArg List.length hmid
    have hyx : x.length=y := by simpa using congrArg List.head? hright
    have hjoin' : Joined 9 mid := by
      intro before after' a b h
      apply hjoin (preXs++before) (after'++x::after)
      simp [hsplit,h,List.append_assoc]
    have Hfull : ∀ a∈mid, a.length=2*7-1 ∧ (Alternate (9-1) 9 a ∨ Alternate 9 (9-1) a) := by
      intro a ha
      have hh : a.length∈List.replicate 6 13 := hmid ▸ List.mem_map.mpr ⟨a,ha,rfl⟩
      exact ⟨(List.mem_replicate.mp hh).2,halt a (by simp [hsplit,ha])⟩
    have hm := full_joined_group (b:=9) (R:=7) (by decide) (by decide) (by omega) hjoin' Hfull
    have hmidne : mid≠[] := by intro hz; simp [hz] at hlen
    have hx0 : x.head?=some 8 := by
      have eq : xs = (preXs++mid.dropLast) ++ mid.getLast hmidne :: x :: after := by
        rw [hsplit]
        have z := List.dropLast_append_getLast hmidne
        conv_lhs => rw [←z]
        simp [List.append_assoc]
      exact (hjoin _ _ _ _ eq).2
    obtain ⟨tail,hxt⟩ := three hx0 (by omega) (halt x (by simp [hsplit]))
    have hprefix : ls=(pre++preXs.flatten) ++ (blocks 9 7 6 ++ [8,9,8]) ++
        (tail ++ after.flatten ++ post) := by
      have hex : xs.flatten = preXs.flatten ++ mid.flatten ++ x ++ after.flatten := by
        rw [hsplit]
        simp only [List.flatten_append,List.flatten_cons,List.append_assoc]
      have hmidflat : mid.flatten = blocks 9 7 6 := by
        rw [hm,hlen]
        rfl
      rw [he,hex,hmidflat,hxt]
      simp only [List.cons_append,List.nil_append,List.append_assoc]
    have hfactor := completedChains_factor (pre++preXs.flatten) (blocks 9 7 6 ++ [8,9,8])
      (tail ++ after.flatten ++ post) (by simp) (by simp [hp])
    have hcomp : completedChains (blocks 9 7 6 ++ [8,9,8]) = headCells := by
      rw [completedChains_append,blocks_complete]
      rfl
    rw [←hprefix,hcomp] at hfactor
    exact hcap (hreal _ hfactor)

def StrongGuard (xs : List ℕ) : Prop :=
  ∀ pre post y, xs = pre ++ List.replicate 6 13 ++ y::post → y≤2

theorem group_mass {ls d pre post : List ℕ} {xs : List (List ℕ)}
    (hreal : RealizesChains 13 ls d) (hcap : ¬ CellFactor 13 headCells d)
    (he : ls = pre ++ xs.flatten ++ post) (hp : post ≠ [])
    (hjoin : Joined 9 xs)
    (hsize : ∀ x ∈ xs, x.length ≤ 13)
    (halt : ∀ x ∈ xs, Alternate 8 9 x ∨ Alternate 9 8 x) :
    6*((xs.map List.length).sum : ℚ) ≤ 76*xs.length+16 := by
  have Hguard : StrongGuard (xs.map List.length) := guard hreal hcap he hp hjoin halt
  have hn : 6*(xs.map List.length).sum ≤ 76*xs.length+16 := by
    cases xs with
    | nil => simp
    | cons a rest =>
      by_cases hr : rest=[]
      · subst rest
        have ha := hsize a (by simp)
        simp
        omega
      let z := rest.getLast hr
      let mid := rest.dropLast
      have decomp : a::rest=[a]++mid++[z] := by
        simpa [z,mid] using congrArg (List.cons a) (List.dropLast_append_getLast hr).symm
      have hlocal : ∀ n∈mid.map List.length, n=13 ∨ n≤11 := by
        intro n h
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        have hm : x∈a::rest := by simp [decomp,hx]
        by_cases hfull : x.length=13
        · exact Or.inl hfull
        obtain ⟨l,r,hmid⟩ := List.mem_iff_append.mp hx
        have e : a::rest = ([a]++l)++x::(r++[z]) := by simp [decomp,hmid,List.append_assoc]
        have ha := short_internal_loses_two (b:=9) (R:=7) (by decide) hjoin e
          (by simp) (by simp) (by have := hsize x hm; omega) (halt x hm)
        exact Or.inr ha
      have hg : StrongGuard ([a.length] ++ mid.map List.length) := by
        intro l r y h
        apply Hguard l (r++[z.length]) y
        rw [decomp]
        simp only [List.map_append,List.map_singleton]
        rw [h]
        simp [List.append_assoc]
      have hg' : SuccessorPayment551.Guard 13 6 ([a.length] ++ mid.map List.length) := by
        intro l r y h
        have hy := hg l r y h
        omega
      have hi := SuccessorPayment551.core 13 6 (by decide) _ hg'
        (mid.map List.length) 0 [a.length] (by decide) (by simp)
        (fun x hx => by have H := hlocal x hx; omega)
      change (6:ℤ)*((mid.map List.length).sum:ℤ) ≤
        76*((mid.map List.length).length:ℤ)+12 at hi
      have hc : 6*(mid.map List.length).sum ≤ 76*(mid.map List.length).length+12 := by
        exact_mod_cast hi
      have ha := hsize a (by simp)
      have hz := hsize z (by simp [decomp])
      rw [decomp]
      simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,
        List.length_append,List.length_singleton] at *
      rw [List.length_map] at hc
      omega
  exact_mod_cast hn

theorem split_group_mass
    {ls d pre post g : List ℕ} (hreal : RealizesChains 13 ls d)
    (hcap : ¬ CellFactor 13 headCells d)
    (he : ls = pre ++ g ++ post) (hp : post ≠ [])
    (hbin : ∀ x ∈ g, Binary 9 x) (hgood : g.IsChain (fun x y => groupRel 9 x y))
    (hsize : ∀ x ∈ g.splitBy altRel, x.length ≤ 13) :
    (6 : ℚ)*g.length ≤ 76*(g.splitBy altRel).length+16 := by
  have H := group_mass hreal hcap (xs := g.splitBy altRel)
    (by simpa using he) hp (joined_of_split hgood) hsize
    (fun x hx => alternate_in_split hbin hx)
  rw [← List.length_flatten, List.flatten_splitBy] at H
  exact H

theorem segment_ledger
    {ls d pre post mid : List ℕ} (hreal : RealizesChains 13 ls d)
    (hcap : ¬ CellFactor 13 headCells d)
    (he : ls = pre ++ mid ++ post) (hp : post ≠ [])
    (hsize : ∀ g ∈ mid.splitBy (groupRel 9), ∀ x ∈ g.splitBy altRel, x.length ≤ 13) :
    let U := badChars 9 mid
    let J := edgeCount (nearEdge 9) mid
    let Z := edgeCount (zeroEdge 9) mid
    (6:ℚ)*mid.length ≤ 76*J+(76+16)*(U+Z+1)+6*U := by
  intro U J Z
  let C : ℚ := 76
  let E : ℚ := 16
  let gs := mid.splitBy (groupRel 9)
  have hn (g) (hg : g ∈ gs) : g ≠ [] := List.ne_nil_of_mem_splitBy hg
  have hc (g) (hg : g ∈ gs) : g.IsChain (fun x y => groupRel 9 x y) :=
    List.isChain_of_mem_splitBy hg
  have hf : gs.flatten = mid := List.flatten_splitBy _ _
  have hlocal : ∀ g∈gs, (6:ℚ)*g.length ≤
      C*(edgeCount (nearEdge 9) g : ℚ) + (C+E)*(goodMark 9 g : ℚ) +
       (6:ℚ)*(badChars 9 g : ℚ) := by
    intro g hm
    rcases good_chain_or_single 9 g (hn g hm) (hc g hm) with hh | ⟨x,rfl,hx⟩
    · obtain ⟨gl,gr,hg⟩ := List.mem_iff_append.mp hm
      have hmf : mid = gl.flatten ++ g ++ gr.flatten := by
        rw [← hf,hg]
        simp [List.append_assoc]
      have hl : ls = (pre ++ gl.flatten) ++ g ++ (gr.flatten ++ post) := by
        simp [he,hmf,List.append_assoc]
      have H := split_group_mass hreal hcap
        hl (by simp [hp]) hh (hc g hm) (hsize g hm)
      rw [split_count _ _ (hn g hm), alt_edge_count 9 g hh (hc g hm)] at H
      rw [mark_good 9 g hh,badChars_zero 9 g hh]
      push_cast at H ⊢
      dsimp [C,E] at *
      linarith
    · simp [mark_single_bad 9 x hx,edgeCount,badChars,badChar,hx]
  have H := sum_group_bounds 9 6 C E gs hlocal
  have HJ := edge_flatten (nearEdge 9) gs
  have HU := sum_good_bad 9 gs hn hc
  rw [hf] at H HJ HU
  have hC : 0 ≤ C := by norm_num [C]
  have hE : 0 ≤ E := by norm_num [E]
  have HJQ : ((gs.map (edgeCount (nearEdge 9))).sum : ℚ) ≤ J := by
    dsimp [J]
    exact_mod_cast HJ
  have hG : goodCount 9 gs ≤ U+Z+1 := by
    by_cases hm : mid = []
    · simp [gs,goodCount,hm]
    · have ht := split_count (groupRel 9) mid hm
      have hbnd := bad_edges_bound 9 mid
      change gs.length = _ at ht
      dsimp [U,Z]
      omega
  have HGQ : (goodCount 9 gs : ℚ) ≤ (U+Z+1 : ℕ) := by exact_mod_cast hG
  have dJ := mul_le_mul_of_nonneg_left HJQ hC
  have dG := mul_le_mul_of_nonneg_left HGQ (add_nonneg hC hE)
  dsimp [U] at *
  push_cast at dG ⊢
  dsimp [C,E] at *
  linarith

theorem paid_chain_count
    {ls d pre post : List ℕ} (hreal : RealizesChains 13 ls d)
    (hcap : ¬ CellFactor 13 headCells d)
    (he : ls = pre ++ interior ls ++ post) (hp : post ≠ [])
    (hbound : ∀ x∈ls, 1≤x ∧ x≤9) (htrap : FourChainTrap 9 ls)
    (halt : BoundedAlternation 13 (interiorLosses 9 ls)) :
    (6:ℚ)*((ls.length-2 : ℕ):ℚ) ≤
      76 * ((2*lossMass 9 ls - (ls.length-3)+1 : ℕ):ℚ) + 16 := by
  let B : ℚ := ordinaryBadCount 9 ls
  let W : ℚ := oneCount ls
  let A : ℚ := excessWitness 9 ls
  let U := badChars 9 (interior ls)
  let Z := edgeCount (zeroEdge 9) (interior ls)
  let J := edgeCount (nearEdge 9) (interior ls)
  let N := 2*lossMass 9 ls - (ls.length-3)+1
  have HS := segment_ledger hreal hcap he hp
    (chain_piece_cap 9 7 (by omega) (by omega) halt)
  change (6:ℚ)*(interior ls).length ≤ (76:ℚ) * J +
    ((76:ℚ) + (16:ℚ))*(U+Z+1)+(6:ℚ)*U at HS
  rw [interior_length] at HS
  have hc : (0:ℚ)<76 := by norm_num
  have he0 : (0:ℚ)≤16 := by norm_num
  have hU : (U:ℚ) ≤ B+W := by
    dsimp [U,B,W]
    rw [bad_chars_interior 9 ls (by omega) (fun x hx => (hbound x hx).2)]
    exact_mod_cast interiorLosses_removed 9 ls
  have hZ : (Z:ℚ) ≤ 2*W := by
    dsimp [Z,W]; rw [edge_zero_interior]
    exact_mod_cast doubleMax_count_le_twice_singletons ls hbound htrap
  have hJ : (J:ℚ) ≤ A := by
    dsimp [J,A]; rw [edge_near_interior]
    exact_mod_cast doubleNearMax_count_le_excess (b:=9) (by omega) ls
  have hpay := weighted_defect_payment (b:=9) (by omega) ls hbound htrap
  have hN : 2*B+8*W+A+1 ≤ (N:ℚ) := by
    have hm : 4 ≤ 9-3 := by omega
    have hn := Nat.mul_le_mul_right (oneCount ls) (show 8 ≤ 2*(9-3) by omega)
    have ht : 2*ordinaryBadCount 9 ls + 8*oneCount ls + excessWitness 9 ls + 1 ≤ N := by
      dsimp [N]
      omega
    dsimp [B,W,A]
    exact_mod_cast ht
  have hB : (16:ℚ)+6 ≤ 76 := by norm_num
  have hW : 3*(16:ℚ)+6 ≤ 5*76 := by norm_num
  have a := mul_le_mul_of_nonneg_left hU (show (0:ℚ) ≤ (6:ℚ) by positivity)
  have c := mul_le_mul_of_nonneg_left hJ (le_of_lt hc)
  have z := mul_le_mul_of_nonneg_left (show (U:ℚ)+Z+1≤B+3*W+1 by linarith)
    (add_nonneg (le_of_lt hc) he0)
  have n := mul_le_mul_of_nonneg_left hN (le_of_lt hc)
  have p := mul_le_mul_of_nonneg_right hB (show 0≤B by positivity)
  have w := mul_le_mul_of_nonneg_right hW (show 0≤W by positivity)
  change (6:ℚ)*((ls.length-2 : ℕ):ℚ) ≤ (76:ℚ)*(N:ℚ)+(16:ℚ)
  linarith

def p : ℚ := 809/76
def t : ℚ := 643/38
theorem from_count
    (ls : List ℕ) (hq : 3≤ls.length) (hbound : ∀ x∈ls, x≤9)
    (hn : ls.length-3≤2*lossMass 9 ls)
    (h : (6:ℚ)*((ls.length-2 : ℕ):ℚ) ≤
      76*((2*lossMass 9 ls - (ls.length-3)+1 : ℕ):ℚ)+16) :
    2*(ls.sum:ℚ) ≤ 2*p+t*((ls.length:ℚ)-1) := by
  have hm := sum_add_chain_deficits 9 ls hbound
  have hmQ : (ls.sum:ℚ)+ (lossMass 9 ls:ℚ) = (9:ℚ)*ls.length := by exact_mod_cast hm
  have hc : (0:ℚ)<76 := by norm_num
  rw [Nat.cast_sub (show 2≤ls.length by omega),Nat.cast_add,
    Nat.cast_sub hn,Nat.cast_sub hq] at h
  push_cast at h
  apply le_of_mul_le_mul_left _ hc
  have heq : (76:ℚ) * (2*p + t*((ls.length:ℚ)-1)) =
      (76:ℚ)*(2*(9:ℚ)-1)*(ls.length:ℚ) - (6:ℚ)*ls.length +
        4*(76:ℚ) + 2*6 + (16:ℚ) := by
    unfold p t
    ring
  rw [heq]
  linarith only [h, congrArg (fun x : ℚ => (76:ℚ)*x) hmQ]

theorem chain_sum_paid
    {hk : 7≤16} {path : OverlapPath 16} {hp : IsBlockAligned path}
    (segment : BlockAlignedLightSegment hk path hp) {ls : List ℕ}
    (hreal : RealizesChains 13 ls segment.deficitString)
    (hne : ls ≠ []) (hpos : ∀ x∈ls, 1≤x) :
    2*(ls.sum:ℚ) ≤ 2*p+t*((ls.length:ℚ)-1) := by
  have H := actual_segment_returnAvoidance (by decide : 7≤15) segment
  have hp' : period 15 = 10 := by decide
  have hpb := chain_bound_of_pure hreal H.basic.pure
  rw [hp'] at hpb
  have hprice : (10:ℚ) ≤ p := by norm_num [p]
  have hprices : (36:ℚ) ≤ 2*p+t := by norm_num [p,t]
  by_cases htwo : 2≤ls.length
  · have hb := chain_bound_of_basic (by rw [hp']; omega) hreal hpos H.basic htwo
    rw [hp'] at hb
    by_cases hthree : 3≤ls.length
    · have ht := fourChainTrap_of_universal hreal (H.residueZero (by omega))
      rw [hp'] at ht
      have HH : BoundedAlternation 13 (interiorLosses 9 ls) := by
        obtain ⟨h₁,h₂⟩ := GeneralAlt.CollisionFormula.both_of_hits 5 7 (by decide) GeneralAlt.CollisionFormula.hits16 segment
        exact GeneralAlt.interiorCut (R:=7) (by decide) (by decide) hb hreal
          (by simpa using h₁)
          (by simpa using h₂)
      obtain ⟨pre,post,hpost,he⟩ := interior_decomp ls hthree
      have Hcount := paid_chain_count hreal
        (GeneralAlt.CollisionFormula.excludes_at (n:=15) (by decide) hit segment) he hpost (fun x hx => ⟨hpos x hx,hb x hx⟩) ht HH
      have hp := weighted_defect_payment (b:=9) (by decide)
        ls (fun x hx => ⟨hpos x hx,hb x hx⟩) ht
      exact from_count ls hthree hb (by omega) Hcount
    · have hlen : ls.length = 2 := by omega
      have hmass := sum_add_chain_deficits 9 ls hb
      have hq : (ls.sum:ℚ) ≤ 2*(9:ℚ) := by
        have hn : ls.sum ≤ 2*9 := by rw [hlen] at hmass; omega
        exact_mod_cast hn
      rw [hlen]
      change 2*(ls.sum:ℚ) ≤ 2*p + t*((2:ℚ)-1)
      rw [show (2:ℚ)-1=1 by norm_num,mul_one]
      linarith only [hq,hprices]
  · have hlen : ls.length = 1 := by
      have := List.length_pos_iff.mpr hne
      omega
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hlen
    have hx : (x:ℚ) ≤ (9:ℚ)+1 := by
      have hh := hpb x (by simp)
      exact_mod_cast (show x≤9+1 by omega)
    simp only [List.sum_singleton,List.length_cons,List.length_nil,Nat.zero_add,
      Nat.cast_one,sub_self,mul_zero,add_zero]
    linarith


theorem packing : SuperpermutationLowerBound.ChainReturns.ActualPacking 16 (by decide) p t := by
  intro P hP segment
  change ChainPacking 13 p t segment.deficitString
  intro gaps hg before after hd
  have hrz := realizes_chainLengths (by decide : 3≤13) hg hd
  have H := chain_sum_paid segment hrz
    (chainLengthsFrom_nonempty 13 1 gaps) (chainLengths_positive 13 gaps)
  rw [chainLengths_sum,chainLengths_length] at H
  push_cast at H
  linarith

theorem word16 (w : Almanac.Word 16) (hw : Almanac.IsSuperpermutation 16 w) :
    22318554324981 ≤ w.length := by
  have h : SuperpermutationLowerBound.ChainReturns.bound 16 p t ≤ w.length := by
    apply SuperpermutationLowerBound.ChainReturns.word_bound_of_actualPacking (by decide)
    · constructor <;> norm_num [p,t]
    · exact packing
    · intro v hl hp
      obtain ⟨u,z,he⟩ := hw v hp hl
      exact ⟨u,z,he.symm⟩
  have he : SuperpermutationLowerBound.ChainReturns.bound 16 p t = 22318554324981 := by
    unfold SuperpermutationLowerBound.ChainReturns.bound SuperpermutationLowerBound.ChainReturns.lam
      SuperpermutationLowerBound.ChainReturns.intercept p t
    dsimp only
    rw [←Int.ceil_toNat,Rat.ceil_def']
    decide +kernel
  rwa [he] at h

#print axioms hit
#print axioms word16
end Gate16_551
