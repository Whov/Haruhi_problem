import SmallGroup552
import PaidWholeLedger
import PaidInterface
namespace SmallLedger552
set_option maxHeartbeats 1000000
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open PaidMotif Group530 Endpoints552
def width (R r : ℕ) : ℚ := ((2*R-3:ℕ):ℚ)-2/r

theorem width_ge (R r : ℕ) (hR : 6≤R) (hr : 2≤r) : 8≤width R r := by
  have hRq : (9:ℚ)≤((2*R-3:ℕ):ℚ) := by exact_mod_cast (show 9≤2*R-3 by omega)
  have hrq : (2:ℚ)≤r := by exact_mod_cast hr
  have h : (2:ℚ)/r≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold width
  linarith

theorem defect_mass (C E J U Z B W D N M : ℚ)
    (hc : 8≤C) (he : 0≤E) (heu : E≤8) (hcost : E+1≤C)
    (hb : 0≤B) (hw : 0≤W)
    (hu : U≤B+W) (hz : Z≤2*W) (hj : J≤D)
    (hd : 2*B+8*W+D+1≤N)
    (hm : M≤C*J+(C+E)*(U+Z+1)+U) :
    M≤C*N+E := by
  have h1 := mul_le_mul_of_nonneg_left hj (by linarith : 0≤C)
  have h2 := mul_le_mul_of_nonneg_left (show U+Z+1≤B+3*W+1 by linarith)
    (by linarith : 0≤C+E)
  have h3 := mul_le_mul_of_nonneg_left hd (by linarith : 0≤C)
  have h4 := mul_nonneg (show 0≤C-E-1 by linarith) hb
  have h5 := mul_nonneg (show 0≤5*C-(3*E+1) by linarith) hw
  nlinarith

theorem endpoint_bounds (r : ℕ) (hr : 2≤r) :
    0≤endpointLoss r ∧ endpointLoss r≤8 := by
  have hrq : (2:ℚ)≤r := by exact_mod_cast hr
  have hi : (4:ℚ)/r≤2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold endpointLoss
  constructor
  · positivity
  · linarith

theorem segment_ledger (b R r s : ℕ) (hb : 1 ≤ b) (hR : 6 ≤ R) (hr : 2≤r)
    {ls pre post mid : List ℕ} (hflank : NoFlank b R ls)
    {d : List ℕ} (hreal : RealizesChains (s-2) ls d)
    (hcap : ¬ CellFactor (s-2) (repeatedCells (cells b (R-1)) r) d)
    (he : ls = pre ++ mid ++ post) (hp : post ≠ [])
    (hsize : ∀ g ∈ mid.splitBy (groupRel b), ∀ x ∈ g.splitBy altRel, x.length ≤ 2*R-1) :
    let U := badChars b mid
    let J := edgeCount (nearEdge b) mid
    let Z := edgeCount (zeroEdge b) mid
    let C : ℚ := width R r
    let E : ℚ := endpointLoss r
    (mid.length:ℚ) ≤ C*J+(C+E)*(U+Z+1)+U := by
  intro U J Z C E
  let gs := mid.splitBy (groupRel b)
  have hn (g) (hg : g ∈ gs) : g ≠ [] := List.ne_nil_of_mem_splitBy hg
  have hc (g) (hg : g ∈ gs) : g.IsChain (fun x y => groupRel b x y) :=
    List.isChain_of_mem_splitBy hg
  have hf : gs.flatten = mid := List.flatten_splitBy _ _
  have hlocal : ∀ g∈gs, (g.length:ℚ) ≤
      C*(edgeCount (nearEdge b) g : ℚ) + (C+E)*(goodMark b g : ℚ) +
       (badChars b g : ℚ) := by
    intro g hm
    rcases good_chain_or_single b g (hn g hm) (hc g hm) with hh | ⟨x,rfl,hx⟩
    · obtain ⟨gl,gr,hg⟩ := List.mem_iff_append.mp hm
      have hmf : mid = gl.flatten ++ g ++ gr.flatten := by
        rw [← hf,hg]
        simp [List.append_assoc]
      have hl : ls = (pre ++ gl.flatten) ++ g ++ (gr.flatten ++ post) := by
        simp [he,hmf,List.append_assoc]
      have hp' : gr.flatten++post ≠ [] := by simp [hp]
      have H := SmallGroup552.group_mass hb (by omega) hr hl hflank hreal hcap hp' hh (hc g hm) (hsize g hm)
      rw [split_count _ _ (hn g hm), alt_edge_count b g hh (hc g hm)] at H
      rw [mark_good b g hh,badChars_zero b g hh]
      push_cast at H
      dsimp [C,E,width]
      linarith
    · simp [mark_single_bad b x hx,edgeCount,badChars,badChar,hx]
  have H := sum_group_bounds b 1 C E gs (by simpa only [one_mul] using hlocal)
  have HJ := edge_flatten (nearEdge b) gs
  have HU := sum_good_bad b gs hn hc
  rw [hf] at H HJ HU
  have hC : 0≤C := (by norm_num : (0:ℚ)≤8).trans (width_ge R r hR hr)
  have hE : 0≤E := (endpoint_bounds r hr).1
  have HJQ : ((gs.map (edgeCount (nearEdge b))).sum : ℚ) ≤ J := by
    dsimp [J]
    exact_mod_cast HJ
  have hG : goodCount b gs ≤ U+Z+1 := by
    by_cases hm : mid = []
    · simp [gs,goodCount,hm]
    · have ht := split_count (groupRel b) mid hm
      have hbnd := bad_edges_bound b mid
      change gs.length = _ at ht
      dsimp [U,Z]
      omega
  have HGQ : (goodCount b gs : ℚ) ≤ (U+Z+1 : ℕ) := by exact_mod_cast hG
  have dJ := mul_le_mul_of_nonneg_left HJQ hC
  have dG := mul_le_mul_of_nonneg_left HGQ (add_nonneg hC hE)
  dsimp [U] at *
  push_cast at dG ⊢
  linarith

theorem paid_chain_count (b R r s : ℕ) (hb : 7≤b) (hR : 6≤R) (hr : 2≤r)
    (hcost : endpointLoss r+1≤width R r)
    {ls pre post : List ℕ} (hflank : NoFlank b R ls)
    {d : List ℕ} (hreal : RealizesChains (s-2) ls d)
    (hcap : ¬ CellFactor (s-2) (repeatedCells (cells b (R-1)) r) d)
    (he : ls = pre ++ interior ls ++ post) (hp : post ≠ [])
    (hbound : ∀ x∈ls, 1≤x ∧ x≤b) (htrap : FourChainTrap b ls)
    (halt : BoundedAlternation (2*R-1) (interiorLosses b ls)) :
    ((ls.length-2 : ℕ):ℚ) ≤
      width R r * ((2*lossMass b ls - (ls.length-3)+1 : ℕ):ℚ) + endpointLoss r := by
  let B : ℚ := ordinaryBadCount b ls
  let W : ℚ := oneCount ls
  let A : ℚ := excessWitness b ls
  let U := badChars b (interior ls)
  let Z := edgeCount (zeroEdge b) (interior ls)
  let J := edgeCount (nearEdge b) (interior ls)
  let N := 2*lossMass b ls - (ls.length-3)+1
  let C : ℚ := width R r
  have hc : (8:ℚ)≤C := width_ge R r hR hr
  have HS := segment_ledger b R r s (by omega) hR hr hflank hreal hcap he hp
    (chain_piece_cap b R (by omega) (by omega) halt)
  change ((interior ls).length:ℚ) ≤ C*J+(C+endpointLoss r)*(U+Z+1)+U at HS
  rw [interior_length] at HS
  have hU : (U:ℚ) ≤ B+W := by
    dsimp [U,B,W]
    rw [bad_chars_interior b ls (by omega) (fun x hx => (hbound x hx).2)]
    exact_mod_cast interiorLosses_removed b ls
  have hZ : (Z:ℚ) ≤ 2*W := by
    dsimp [Z,W]; rw [edge_zero_interior]
    exact_mod_cast doubleMax_count_le_twice_singletons ls hbound htrap
  have hJ : (J:ℚ) ≤ A := by
    dsimp [J,A]; rw [edge_near_interior]
    exact_mod_cast doubleNearMax_count_le_excess (b:=b) (by omega) ls
  have hpay := weighted_defect_payment (b:=b) (by omega) ls hbound htrap
  have hN : 2*B+8*W+A+1 ≤ (N:ℚ) := by
    have hm : 4 ≤ b-3 := by omega
    have hn := Nat.mul_le_mul_right (oneCount ls) (show 8 ≤ 2*(b-3) by omega)
    have ht : 2*ordinaryBadCount b ls + 8*oneCount ls + excessWitness b ls + 1 ≤ N := by
      dsimp [N]
      omega
    dsimp [B,W,A]
    exact_mod_cast ht
  exact defect_mass C (endpointLoss r) J U Z B W A N _ hc (endpoint_bounds r hr).1 (endpoint_bounds r hr).2 hcost (by positivity) (by positivity)
    hU hZ hJ hN HS

#print axioms segment_ledger
#print axioms paid_chain_count
end SmallLedger552
