import Toll530
import PaidMotif
import SuperpermutationLowerBound.Refinement.ReturnPeriod
namespace Flank530
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open PaidMotif

theorem cells_pair (x k : ℕ) :
    PaidMotif.cells x (k+1) =
      repeatedCells (completedPair (x-1) x) k ++ completedChain (x-1) := by
  induction k with
  | zero => simp [PaidMotif.cells,PaidMotif.piece,completedChains,alternatingLengths,repeatedCells]
  | succ k ih =>
    simp only [PaidMotif.cells,PaidMotif.piece, Nat.add_sub_cancel] at ih ⊢
    simp only [alternatingLengths, completedChains, repeatedCells, completedPair]
    rw [List.append_assoc, ih]
    simp [List.append_assoc,completedPair]

theorem motif_chart {m R : ℕ} (hm : 4≤m) (hR : 1≤R)
    (hp : (cellNormalization (3*m) (by omega) (completedPair (2*m-2) (2*m-1)))^R=1) :
    cellNormalization (3*m) (by omega) (cells (2*m-1) R) =
      (cellRho (3*m) (by omega) * (cellG (3*m) (by omega))⁻¹)⁻¹ := by
  let n := 3*m
  let hn : 7≤n := by dsimp [n]; omega
  let N := cellNormalization n hn
  let G := cellG n hn
  let ρ := cellRho n hn
  let q := 2*m-1
  let B := ρ*G⁻¹
  let x := completedChain (q-1)
  let y := completedChain q
  let P := completedPair (q-1) q
  change N (cells q R)=B⁻¹
  have hR' : R-1+1=R := by omega
  have hg : G^q=G⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    rw [← pow_succ,show q+1=2*m by dsimp [q]; omega]
    exact cellG_return_residue0 m hn
  have hy : N y=B := by
    change cellNormalization n hn (completedChain q)=B
    rw [completedChain_normalization n hn q (by dsimp [q]; omega)]
    change ρ * G^q = B
    rw [hg]
  have hP : N P = B * N x := by
    change N (x++y)=_
    rw [show N (x++y)=N y*N x from cellNormalization_append n hn x y,hy]
  have hp' : (B*N x)^((R-1)+1)=1 := by
    rw [hR',←hP]
    simpa [P,q,show 2*m-1-1=2*m-2 by omega] using hp
  refine Toll530.motif_normalization (N x) B (N (cells q R)) (r:=R-1) ?_ hp'
  have H := cells_pair q (R-1)
  rw [hR'] at H
  rw [H]
  change N (repeatedCells P (R-1) ++ x) = _
  rw [show N (repeatedCells P (R-1) ++ x)=N x*N (repeatedCells P (R-1))
    from cellNormalization_append n hn _ _]
  rw [show N (repeatedCells P (R-1))=(N P)^(R-1)
    from repeatedCells_normalization n hn P _,hP]

theorem actual_factor {m R L : ℕ} (hm : 4≤m) (hR : 1≤R)
    (hL : 1≤L) (hL' : L≤2*m-1)
    (hp : (cellNormalization (3*m) (by omega) (completedPair (2*m-2) (2*m-1)))^R=1)
    {hk : 7≤3*m+1} {p : OverlapPath (3*m+1)} {hpa : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hpa) :
    ¬ CellFactor (3*m-2)
      (completedChain L ++ cells (2*m-1) R ++ List.replicate (2*m-1-L) false)
      seg.deficitString := by
  apply actual_identity_cell_avoidance (3*m) (by omega) p hpa seg
  · simp [completedChain]
  · simp only [cellNormalization_append,cellNormalization_replicate_false,
      completedChain_normalization _ _ _ hL, motif_chart hm hR hp]
    exact Toll530.cancellation _ _ _ (cellG_return_residue0 m (by omega)) (by omega) rfl

theorem flank_mark {b R L K : ℕ} {ls pre post : List ℕ}
    (he : ls=pre ++ L :: (piece b R ++ K :: post)) (hk : b-L≤K-1) :
    MarkFactor (completedChain L ++ cells b R ++ List.replicate (b-L) false)
      (chainCells ls) := by
  let mid := L :: piece b R
  have eq : ls=pre ++ mid ++ (K::post) := by simpa [mid,List.append_assoc] using he
  have hmid : mid ≠ [] := by simp [mid]
  have hx : pre ++ mid ≠ [] := by simp [mid]
  -- Instead split off the explicitly retained right prefix.
  let t := List.replicate (K-1-(b-L)) false ++ (if post=[] then [] else true::chainCells post)
  have hpad : chainCells (K::post) = List.replicate (b-L) false ++ t := by
    unfold t
    rw [chainCells,←List.append_assoc,← List.replicate_add,show b-L+(K-1-(b-L))=K-1 by omega]
  rw [eq,chainCells_append hx (by simp),hpad]
  have hcomp : completedChains mid = completedChain L ++ cells b R := by rfl
  by_cases hz : pre=[]
  · subst pre
    simp only [List.nil_append]
    refine ⟨[],t,?_⟩
    rw [←hcomp,completedChains_eq mid hmid]
    simp [List.append_assoc]
  · rw [chainCells_append hz hmid]
    refine ⟨chainCells pre ++ [true],t,?_⟩
    rw [←hcomp,completedChains_eq mid hmid]
    simp [List.append_assoc]

theorem actual_flanks {m R L K : ℕ} (hm : 4≤m) (hR : 1≤R)
    (hL : 1≤L) (hL' : L≤2*m-1) (hK : 2*m≤L+K)
    (hp : (cellNormalization (3*m) (by omega) (completedPair (2*m-2) (2*m-1)))^R=1)
    {hk : 7≤3*m+1} {p : OverlapPath (3*m+1)} {hpa : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hpa)
    {ls pre post : List ℕ} (hreal : RealizesChains (3*m-2) ls seg.deficitString)
    (he : ls=pre ++ L :: (piece (2*m-1) R ++ K :: post)) : False :=
  actual_factor hm hR hL hL' hp seg (hreal _ (flank_mark he (by omega)))

#print axioms motif_chart
#print axioms actual_factor
#print axioms actual_flanks
end Flank530
