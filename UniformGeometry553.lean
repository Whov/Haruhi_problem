import SlotGeometry
import Flank530
namespace UniformGeometry553
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open SuperpermutationLowerBound.Refinement.SlotDetector
open PaidMotif
set_option maxHeartbeats 2000000

private theorem rep_succ_right (T : List Bool) (k : ℕ) :
    repeatedCells T (k+1)=repeatedCells T k++T := by
  induction k with
  | zero => simp [repeatedCells]
  | succ k ih =>
    change T ++ repeatedCells T (k+1) = (T++repeatedCells T k)++T
    rw [ih,List.append_assoc]

/-- A literal collision in three copies. The required pair order is
only the established algebraic return of the longer alternating pair. -/
theorem triple_excludes_from_slots (v b R : ℕ) (hv : 18≤v+7) (hb : 4≤b) (hR : 4≤R)
    (hG : (cellG (v+7) (by omega))^(b+1)=1)
    (hPair : (cellNormalization (v+7) (by omega) (completedPair (b-1) b))^R=1)
    (hslot : ∀ i : Fin (v+8),
      let G := cellG (v+7) (by omega)
      let ρ := cellRho (v+7) (by omega)
      let A := ρ*G⁻¹^2
      let B := ρ*G⁻¹
      (G^4) (index (v:=v) (v+4) 2 i) =
        (A⁻¹*B⁻¹*A⁻¹*B*A*B*A⁻¹*B⁻¹) (index (v:=v) 0 0 i))
    {hk : 7≤v+8} {p : OverlapPath (v+8)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (v+5) (repeatedCells (cells b (R-1)) 3) seg.deficitString := by
  let n := v+7
  let hn : 7≤n := by dsimp [n]; omega
  let N := cellNormalization n hn
  let G := cellG n hn
  let ρ := cellRho n hn
  let A := ρ*G⁻¹^2
  let B := ρ*G⁻¹
  let T := completedPair (b-1) b
  let P := cells b (R-1)
  let a := repeatedCells T (R-3) ++ List.replicate (b-3) false
  let c := P++P++T
  let u := true :: (completedChain b ++ completedChain (b-1))
  let z := List.replicate (b-3) false ++ [true] ++ completedChain b ++
    repeatedCells T (R-4) ++ completedChain (b-1)
  have hPG : P = repeatedCells T (R-2) ++ completedChain (b-1) := by
    have h := Flank530.cells_pair b (R-2)
    rw [show R-2+1=R-1 by omega] at h
    exact h
  have rep1 : repeatedCells T (R-2) = repeatedCells T (R-3) ++ T := by
    rw [show R-2=(R-3)+1 by omega]
    exact rep_succ_right T _
  have rep2 : repeatedCells T (R-2) = T ++ T ++ repeatedCells T (R-4) := by
    rw [show R-2=(R-4)+1+1 by omega]
    simp [repeatedCells,List.append_assoc]
  have cc : completedChain (b-1) = List.replicate (b-3) false ++ [false,true] := by
    unfold completedChain
    rw [show b-1-1=(b-3)+1 by omega,List.replicate_add]
    simp [List.append_assoc]
  have haP : P=a ++ false::u := by
    rw [hPG,rep1]
    change (repeatedCells T (R-3) ++
      (completedChain (b-1) ++ completedChain b)) ++ completedChain (b-1) = _
    have h := congrArg
      (fun q => (repeatedCells T (R-3) ++ (q ++ completedChain b)) ++ completedChain (b-1)) cc
    rw [h]
    simp [a,u,List.append_assoc]
  have hcP : P=T ++ false::z := by
    have hh : completedChain (b-1) = false :: (List.replicate (b-3) false ++ [true]) := by
      unfold completedChain
      rw [show b-1-1=(b-3)+1 by omega]
      rfl
    have ht : T = false :: (List.replicate (b-3) false ++ [true] ++ completedChain b) := by
      change completedChain (b-1)++completedChain b=_
      rw [hh]
      simp [List.append_assoc]
    calc
      P = T++(T++repeatedCells T (R-4)++completedChain (b-1)) := by
        rw [hPG,rep2]
        simp [List.append_assoc]
      _ = T++false::z := by
        have h := congrArg (fun q => T++(q++repeatedCells T (R-4)++completedChain (b-1))) ht
        rw [h]
        simp [z,List.append_assoc]
  have hcA : c=a ++ false::(u++P++T) := by
    change P++P++T=_
    have h := congrArg (fun q => q++P++T) haP
    rw [h]
    simp [List.append_assoc]
  have haW : repeatedCells P 3 = a ++ false::(u++P++P) := by
    change P++(P++(P++[])) = _
    rw [List.append_nil]
    have h := congrArg (fun q => q++(P++P)) haP
    rw [h]
    simp [List.append_assoc]
  have hcW : repeatedCells P 3 = c ++ false::z := by
    change P++(P++(P++[])) = _
    rw [List.append_nil]
    have h := congrArg (fun q => P++(P++q)) hcP
    rw [h]
    simp [c,List.append_assoc]
  have hrow : (cellWord (v+5) a).length+(v+4) < (cellWord (v+5) c).length := by
    simp [hcA,cellWord_append,cellWord_cons,cellDigits,List.length_append] <;> omega
  have hG' : G^(b+1)=1 := hG
  have red (k : ℕ) (hk' : k≤b+1) : G^(b+1-k)=(G⁻¹)^k := by
    rw [inv_pow]
    apply eq_inv_iff_mul_eq_one.mpr
    rw [←pow_add,Nat.sub_add_cancel hk',hG']
  have hA : N (completedChain (b-1))=A := by
    rw [show N (completedChain (b-1))=ρ*G^(b-1)
      from completedChain_normalization _ _ _ (by omega),
      show b-1=b+1-2 by omega,red 2 (by omega)]
  have hB : N (completedChain b)=B := by
    rw [show N (completedChain b)=ρ*G^b from completedChain_normalization _ _ _ (by omega),
      show b=b+1-1 by omega,red 1 (by omega),pow_one]
  have hT : N T=B*A := by
    change N (completedChain (b-1) ++ completedChain b)=_
    rw [show N (_++_)=N (completedChain b)*N (completedChain (b-1))
      from cellNormalization_append _ _ _ _,hA,hB]
  have hTR : (B*A)^R=1 := by
    rw [←hT]
    exact hPair
  have hba (k : ℕ) (hk' : k≤R) : ((B*A)^(R-k))⁻¹=(B*A)^k := by
    suffices (B*A)^(R-k)=((B*A)^k)⁻¹ by rw [this,inv_inv]
    apply eq_inv_iff_mul_eq_one.mpr
    rw [←pow_add,Nat.sub_add_cancel hk',hTR]
  have hPnorm : N P=B⁻¹*(A⁻¹*B⁻¹) := by
    rw [hPG,show N (_++_)=N (completedChain (b-1))*N (repeatedCells T (R-2))
      from cellNormalization_append _ _ _ _,hA]
    rw [show N (repeatedCells T (R-2))=(N T)^(R-2) from repeatedCells_normalization _ _ _ _,hT]
    have eq := congrArg Inv.inv (hba 2 (by omega))
    rw [inv_inv] at eq
    rw [eq,pow_two]
    group
  have haNorm : (N a)⁻¹=(B*A)^3*G^4 := by
    change (N (repeatedCells T (R-3) ++ List.replicate (b-3) false))⁻¹=_
    rw [show N (_++_)=N (List.replicate (b-3) false)*N (repeatedCells T (R-3))
      from cellNormalization_append _ _ _ _,
      show N (List.replicate (b-3) false)=G^(b-3) from cellNormalization_replicate_false _ _ _,
      show N (repeatedCells T (R-3))=(N T)^(R-3) from repeatedCells_normalization _ _ _ _,
      hT,mul_inv_rev,hba 3 (by omega),show b-3=b+1-4 by omega,red 4 (by omega)]
    rw [inv_pow,inv_inv]
  have hcNorm : (N c)⁻¹=(B*A)^3*(A⁻¹*B⁻¹*A⁻¹*B*A*B*A⁻¹*B⁻¹) := by
    change (N (P++P++T))⁻¹=_
    simp only [N,cellNormalization_append]
    change ((N T*N P)*N P)⁻¹=_
    rw [hT,hPnorm]
    rw [show (B*A)^3=(B*A)*(B*A)*(B*A) by rw [pow_succ,pow_two]]
    group <;> simp only [zpow_ofNat,pow_two,mul_assoc]
  apply exclusion seg (repeatedCells P 3) a c false false _ _ haW hcW (v+4) 0 2 0
    (by simp) (by simp) (by simp) (by simp) (by simpa using hrow)
  intro i
  change ((N a)⁻¹) (index (v:=v) (v+4) 2 i) =
    ((N c)⁻¹) (index (v:=v) 0 0 i)
  rw [haNorm,hcNorm]
  simp only [Equiv.Perm.mul_apply]
  apply congrArg (fun y => ((B*A)^3) y)
  exact hslot i

#print axioms triple_excludes_from_slots
end UniformGeometry553
