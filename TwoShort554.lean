import SlotGeometry
import Flank530
namespace TwoShort554
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.ChainReturns
open SuperpermutationLowerBound.Refinement.SlotDetector
open PaidMotif
set_option maxHeartbeats 2000000

theorem rep_add (T : List Bool) (a b : ℕ) :
    repeatedCells T (a+b) = repeatedCells T a ++ repeatedCells T b := by
  induction a with
  | zero => simp [repeatedCells]
  | succ a ih =>
    rw [show a+1+b=(a+b)+1 by omega]
    simp only [repeatedCells,ih,List.append_assoc]

/-- A chart repeat at two short rows, one in each maximal piece. -/
theorem exclude (v b R k l : ℕ) (hb : 4≤b) (hk' : k+3≤R) (hl : l+2≤R)
    (hG : (cellG (v+7) (by omega))^(b+1)=1)
    (hPair : (cellNormalization (v+7) (by omega) (completedPair (b-1) b))^R=1)
    (he : let G := cellG (v+7) (by omega)
          let ρ := cellRho (v+7) (by omega)
          let A := ρ*G⁻¹^2
          let B := ρ*G⁻¹
          (B*A)^(k+3)= A*(B*A)^l*A)
    {hk : 7≤v+8} {p : OverlapPath (v+8)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (v+5) (repeatedCells (cells b (R-1)) 2) seg.deficitString := by
  let n := v+7
  let hn : 7≤n := by dsimp [n]; omega
  let N := cellNormalization n hn
  let G := cellG n hn
  let ρ := cellRho n hn
  let A := ρ*G⁻¹^2
  let B := ρ*G⁻¹
  let T := completedPair (b-1) b
  let P := cells b (R-1)
  let a := repeatedCells T k ++ completedChain (b-1) ++ [false]
  let c := P ++ repeatedCells T l
  have hP : P = repeatedCells T (R-2) ++ completedChain (b-1) := by
    have h := Flank530.cells_pair b (R-2)
    rw [show R-2+1=R-1 by omega] at h
    exact h
  have hbB : completedChain b = false :: false :: (List.replicate (b-3) false ++ [true]) := by
    unfold completedChain
    rw [show b-1=(b-3)+1+1 by omega]
    rfl
  have hbA : completedChain (b-1) = false :: (List.replicate (b-3) false ++ [true]) := by
    unfold completedChain
    rw [show b-1-1=(b-3)+1 by omega]
    rfl
  have ht : T = completedChain (b-1) ++ completedChain b := rfl
  obtain ⟨u,hu⟩ : ∃ u, P=a++false::u := by
    let z := repeatedCells T (R-3-k)++completedChain (b-1)
    have h : P=repeatedCells T k ++ completedChain (b-1) ++ completedChain b ++ z := by
      rw [hP,show R-2=k+(R-3-k+1) by omega,rep_add]
      simp only [repeatedCells,ht,z,List.append_assoc]
    refine ⟨(List.replicate (b-3) false ++ [true])++z,?_⟩
    rw [h,hbB]
    simp [a,List.append_assoc]
  obtain ⟨z,hz⟩ : ∃ z, P=repeatedCells T l++false::z := by
    rw [hP,show R-2=l+(R-2-l) by omega,rep_add,List.append_assoc]
    cases e : R-2-l with
    | zero =>
      refine ⟨List.replicate (b-3) false ++ [true],?_⟩
      simp [repeatedCells,hbA]
    | succ j =>
      refine ⟨List.replicate (b-3) false ++ [true] ++ completedChain b ++
        repeatedCells T j ++ completedChain (b-1),?_⟩
      simp [repeatedCells,ht,hbA,List.append_assoc]
  have haW : repeatedCells P 2 = a ++ false::(u++P) := by
    change P++(P++[])=_
    simpa [List.append_assoc] using congrArg (fun q => q++P) hu
  have hcW : repeatedCells P 2 = c ++ false::z := by
    change P++(P++[])=_
    simpa [c,List.append_assoc] using congrArg (fun q => P++q) hz
  have hcA : c=a++false::(u++repeatedCells T l) := by
    simpa [c,List.append_assoc] using congrArg (fun q => q++repeatedCells T l) hu
  have hrow : (cellWord (v+5) a).length < (cellWord (v+5) c).length := by
    simp [hcA,cellWord_append,cellWord_cons,cellDigits,List.length_append] <;> omega
  have red (j : ℕ) (hj : j≤b+1) : G^(b+1-j)=(G⁻¹)^j := by
    rw [inv_pow]; apply eq_inv_iff_mul_eq_one.mpr
    rw [←pow_add,Nat.sub_add_cancel hj]
    exact hG
  have hA : N (completedChain (b-1))=A := by
    rw [show N (completedChain (b-1))=ρ*G^(b-1) from completedChain_normalization _ _ _ (by omega),
      show b-1=b+1-2 by omega,red 2 (by omega)]
  have hB : N (completedChain b)=B := by
    rw [show N (completedChain b)=ρ*G^b from completedChain_normalization _ _ _ (by omega),
      show b=b+1-1 by omega,red 1 (by omega),pow_one]
  have hT : N T=B*A := by
    rw [ht,show N (_++_)=N (completedChain b)*N (completedChain (b-1))
      from cellNormalization_append _ _ _ _,hA,hB]
  let D := B*A
  have hD : D^R=1 := by change (B*A)^R=1; rw [←hT]; exact hPair
  have hT' : N T=D := hT
  have hrep (j : ℕ) : N (repeatedCells T j)=D^j := by
    rw [show N (repeatedCells T j)=(N T)^j from repeatedCells_normalization _ _ _ _,hT']
  have hnormP : N P=A*D⁻¹^2 := by
    rw [hP,show N (_++_)=N (completedChain (b-1))*N (repeatedCells T (R-2))
          from cellNormalization_append _ _ _ _,hA,hrep]
    congr 1
    rw [inv_pow]
    apply eq_inv_iff_mul_eq_one.mpr
    rw [←pow_add,show R-2+2=R by omega,hD]
  have hnormA : N a=G*A*D^k := by
    change N (repeatedCells T k ++ completedChain (b-1) ++ [false])=_
    simp only [N,cellNormalization_append,cellNormalization_cons,cellNormalization_nil,↓reduceIte,
      one_mul]
    change G*(N (completedChain (b-1))*N (repeatedCells T k))=_
    simp only [hA,hrep,mul_assoc]
  have hnormC : N c=D^l*(A*D⁻¹^2) := by
    change N (P++repeatedCells T l)=_
    rw [show N (_++_)=N (repeatedCells T l)*N P from cellNormalization_append _ _ _ _,hrep,hnormP]
  have hBG : B=A*G := by
    dsimp only [B,A]
    rw [pow_two]
    simp [mul_assoc]
  have hGA : G*A=A⁻¹*D := by
    change G*A=A⁻¹*(B*A)
    rw [hBG]
    simp [mul_assoc]
  have he' : D^(k+3)=A*D^l*A := he
  have hsame : N a=N c := by
    rw [hnormA,hnormC,hGA,mul_assoc,←pow_succ',inv_pow]
    have e : A⁻¹*D^(k+3)*(D^2)⁻¹ = D^l*(A*(D^2)⁻¹) := by
      rw [he']
      simp [mul_assoc]
    rw [show k+3=(k+1)+2 by omega,pow_add,mul_assoc,mul_assoc, mul_inv_cancel, mul_one] at e
    exact e
  apply exclusion seg (repeatedCells P 2) a c false false _ _ haW hcW 0 0 0 0
    (by simp) (by simp) (by simp) (by simp) (by simpa using hrow)
  intro i
  change (N a).symm _ = (N c).symm _
  rw [hsame]
#print axioms exclude
end TwoShort554
