import Return562
import Bridge559
import Coordinates562X
import Coordinates562Y
namespace SuperpermutationLowerBound.Refinement.Cuts562
open Return562 Chart558

set_option maxHeartbeats 4000000

def WX (S : Size) := repeatedCells S.Ecells S.e ++ S.Xcells ++ repeatedCells S.Ecells (S.e-1)
def WY (S : Size) := repeatedCells S.Ecells (S.e-1) ++ S.Ycells ++ repeatedCells S.Ecells S.e
def tailX (S : Size) := completedChain S.u ++ List.replicate (S.v-1) false
def tailY (S : Size) := completedChain S.u ++ List.replicate (S.v-2) false
def CX (S : Size) := repeatedCells S.Ecells S.e ++ S.Xcells ++ repeatedCells S.Ecells (S.e-2) ++ tailX S
def CY (S : Size) := repeatedCells S.Ecells (S.e-1) ++ S.Ycells ++ repeatedCells S.Ecells (S.e-1) ++ tailY S

theorem snoc (w : List Bool) (r : Nat) : repeatedCells w (r+1)=repeatedCells w r++w := by
  induction r with
  | zero => simp [repeatedCells]
  | succ r ih =>
    change w ++ repeatedCells w (r+1) = (w ++ repeatedCells w r) ++ w
    rw [ih,List.append_assoc]

theorem X_split (S : Size) : WX S = CX S ++ [true] := by
  have hp := S.e_ge
  have e : S.Ecells=tailX S++[true] := by simp [Size.Ecells,tailX,completedPair,completedChain,List.append_assoc]
  unfold WX CX
  rw [show repeatedCells S.Ecells (S.e-1) = repeatedCells S.Ecells (S.e-2) ++ S.Ecells by
    conv_lhs => rw [show S.e-1=S.e-2+1 by omega]
    exact snoc _ _,e]
  simp [List.append_assoc]

theorem Y_split (S : Size) : WY S = CY S ++ [false,true] := by
  have hp := S.v_ge
  have he := S.e_ge
  have e : S.Ecells=tailY S++[false,true] := by
    unfold Size.Ecells tailY completedPair
    conv_lhs => rw [show completedChain S.v = List.replicate (S.v-1) false++[true] from rfl,
      show S.v-1=(S.v-2)+1 by omega,List.replicate_add]
    simp [List.append_assoc]
  unfold WY CY
  rw [show repeatedCells S.Ecells S.e = repeatedCells S.Ecells (S.e-1) ++ S.Ecells by
    conv_lhs => rw [show S.e=S.e-1+1 by omega]
    exact snoc _ _,e]
  simp [List.append_assoc]

theorem starts (S : Size) (r : Nat) (hr : 1≤r) (z : List Bool) :
    ∃ rest, repeatedCells S.Ecells r ++ z = false :: rest := by
  have hu := S.u_ge
  cases r with
  | zero => omega
  | succ k =>
    have e : S.Ecells = false :: (List.replicate (S.u-2) false ++ [true] ++ completedChain S.v) := by
      unfold Size.Ecells completedPair
      rw [show completedChain S.u = List.replicate (S.u-1) false ++ [true] from rfl,
        show S.u-1=(S.u-2)+1 by omega,List.replicate_succ]
      rfl
    rw [repeatedCells,e]
    exact ⟨_,rfl⟩

theorem NX (S : Size) :
    S.ρ*S.G*N S (CX S) = S.A^S.e*S.G⁻¹*S.A^S.e := by
  have h := congrArg (N S) (X_split S)
  have he := S.e_ge
  unfold WX at h
  simp only [N,cellNormalization_append,repeatedCells_normalization] at h
  rw [show cellNormalization S.n (by unfold Size.n;omega) S.Ecells=S.A from E_normal S,
      show cellNormalization S.n (by unfold Size.n;omega) S.Xcells=S.A*S.G⁻¹ from X_normal S,
      show cellNormalization S.n (by unfold Size.n;omega) [true]=S.ρ*S.G
        from cellNormalization_singleton_true _ _] at h
  rw [←h]
  calc
    _ = (S.A^(S.e-1)*S.A)*S.G⁻¹*S.A^S.e := by group
    _ = _ := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤S.e)]

theorem NY (S : Size) :
    S.ρ*S.G^2*N S (CY S) = S.A^S.e*S.ρ*S.G⁻¹*S.ρ⁻¹*S.A^S.e := by
  have h := congrArg (N S) (Y_split S)
  have he := S.e_ge
  unfold WY at h
  simp only [N,cellNormalization_append,repeatedCells_normalization] at h
  have z : N S [false,true]=S.ρ*S.G^2 := by
    simp [N,Size.ρ,Size.G,pow_two,mul_assoc]
  rw [show cellNormalization S.n (by unfold Size.n;omega) S.Ecells=S.A from E_normal S,
      show cellNormalization S.n (by unfold Size.n;omega) S.Ycells=S.ρ*S.G⁻¹*S.ρ⁻¹*S.A from Y_normal S,
      show cellNormalization S.n (by unfold Size.n;omega) [false,true]=S.ρ*S.G^2 from z] at h
  rw [←h]
  calc
    _ = S.A^S.e*S.ρ*S.G⁻¹*S.ρ⁻¹*(S.A*S.A^(S.e-1)) := by group
    _ = _ := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤S.e)]

private theorem gval (S : Size) (i : Fin (S.n+1)) : (S.G i).val = Coord560.GF S.n i.val := rfl
private theorem ginv (S : Size) (i : Fin (S.n+1)) : (S.G⁻¹ i).val = Chart558.G S.n i.val := rfl
private theorem rval (S : Size) (i : Fin (S.n+1)) : (S.ρ i).val = Coord560.RF S.n i.val := rfl
private theorem rinv (S : Size) (i : Fin (S.n+1)) : (S.ρ⁻¹ i).val = Chart558.R S.n i.val := rfl
private theorem hi (S : Size) (i : Fin (S.n+1)) : i.val≤18*S.h+4 := by
  have := i.isLt
  have := S.eq
  unfold Size.n at *
  omega
private theorem rotId (n i : Nat) : rot n 0 i=i := by
  by_cases h : i<n
  · simp [rot,h,Nat.mod_eq_of_lt h]
  · simp [rot,h]

theorem alignX (S : Size) (i : Fin (S.x+8)) :
    N S (CX S) (SlotDetector.index 1 2 i) = SlotDetector.index 0 0 i := by
  apply (S.ρ*S.G).injective
  change ((S.ρ*S.G)*N S (CX S)) (SlotDetector.index 1 2 i) =
    (S.ρ*S.G) (SlotDetector.index 0 0 i)
  rw [NX]
  apply Fin.ext
  simp only [Equiv.Perm.mul_apply,gval,ginv,rval,half,Bridge559.index_val,
    Chart558.index,if_false,ite_true,show ¬(1:Nat)=0 by decide,
    Nat.sub_self,rotId,show S.n=S.x+7 from rfl, S.eq]
  exact Coordinates562X.checked S.h i.val S.pos (hi S i)

theorem alignY (S : Size) (i : Fin (S.x+8)) :
    N S (CY S) (SlotDetector.index 0 0 i) = SlotDetector.index (S.x+4) 0 i := by
  apply (S.ρ*S.G^2).injective
  change ((S.ρ*S.G^2)*N S (CY S)) (SlotDetector.index 0 0 i) =
    (S.ρ*S.G^2) (SlotDetector.index (S.x+4) 0 i)
  rw [NY,pow_two]
  apply Fin.ext
  have atoff : S.x+4-1=18*S.h+4-4 := by have := S.eq;omega
  simp only [Equiv.Perm.mul_apply,gval,ginv,rval,rinv,half,Bridge559.index_val,
    Chart558.index,if_false,ite_true,show S.x+4≠0 by omega,
    rotId,show S.n=S.x+7 from rfl,S.eq,atoff]
  exact Coordinates562Y.checked S.h i.val S.pos (hi S i)

theorem actualX (S : Size) {hk : 7≤S.x+8} {p : OverlapPath (S.x+8)}
    {hp : IsBlockAligned p} (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (S.x+5) (WX S) seg.deficitString := by
  have he := S.e_ge
  obtain ⟨w,hw⟩ := starts S S.e (by omega) (S.Xcells++repeatedCells S.Ecells (S.e-1))
  have ha : WX S=[] ++ false::w := by simpa [WX,List.append_assoc] using hw
  have hc : WX S=CX S++true::[] := X_split S
  obtain ⟨rs,hrs⟩ := starts S S.e (by omega) (S.Xcells++repeatedCells S.Ecells (S.e-2)++tailX S)
  have hc' : CX S=false::rs := by simpa [CX,List.append_assoc] using hrs
  apply SlotDetector.exclusion seg (WX S) [] (CX S) false true w [] ha hc 1 0 2 0
      (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) ?_ ?_
  · rw [hc',cellWord_cons,List.length_append]
    simp [cellDigits] <;> omega
  · intro i
    change SlotDetector.index 1 2 i=(N S (CX S)).symm (SlotDetector.index 0 0 i)
    rw [←alignX S i]
    exact ((N S (CX S)).symm_apply_apply _).symm

theorem actualY (S : Size) {hk : 7≤S.x+8} {p : OverlapPath (S.x+8)}
    {hp : IsBlockAligned p} (seg : BlockAlignedLightSegment hk p hp) :
    ¬ CellFactor (S.x+5) (WY S) seg.deficitString := by
  have he := S.e_ge
  obtain ⟨w,hw⟩ := starts S (S.e-1) (by omega) (S.Ycells++repeatedCells S.Ecells S.e)
  have ha : WY S=[] ++ false::w := by simpa [WY,List.append_assoc] using hw
  have hc : WY S=CY S++false::[true] := Y_split S
  apply SlotDetector.exclusion seg (WY S) [] (CY S) false false w [true] ha hc 0 (S.x+4) 0 0
     (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) (by simp <;> omega) ?_ ?_
  · simp <;> omega
  · intro i
    change SlotDetector.index 0 0 i=(N S (CY S)).symm (SlotDetector.index (S.x+4) 0 i)
    rw [←alignY S i]
    exact ((N S (CY S)).symm_apply_apply _).symm

#print axioms actualX
#print axioms actualY
end SuperpermutationLowerBound.Refinement.Cuts562
