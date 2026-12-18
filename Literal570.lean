import Return562
import DeckReturn570
namespace SuperpermutationLowerBound.Refinement.Literal570
open Return562
open DeckReturn570 CycleArithmetic560
open Chart558
set_option maxHeartbeats 3000000

def cut (S : Size) (b : Bool) := if b then S.Xcells else S.Ycells
def shortCells (S : Size) (b : Bool) :=
  cut S b ++ repeatedCells S.Ecells (S.e-1)
def longCells (S : Size) (b : Bool) :=
  cut S b ++ repeatedCells S.Ecells (S.d-2)
def pairedCells (S : Size) (b : Bool) := shortCells S b ++ longCells S (!b)

theorem n_eq (S : Size) : S.n=18*S.h+4 := S.eq
theorem norm_append (S : Size) (x y : List Bool) : N S (x++y)=N S y*N S x :=
  cellNormalization_append _ _ _ _
theorem norm_repeat (S : Size) (x : List Bool) (k : Nat) :
    N S (repeatedCells x k)=(N S x)^k :=
  repeatedCells_normalization _ _ _ _
theorem ShortX (S : Size) :
    N S (shortCells S true) = S.A^S.e * S.G⁻¹ := by
  rw [shortCells,cut,if_pos rfl,norm_append S,norm_repeat S,
    E_normal,X_normal,←mul_assoc,←pow_succ,Nat.sub_add_cancel (by have := S.e_ge;omega)]

theorem factorY (S : Size) :
    S.A⁻¹ * (S.ρ*S.G⁻¹*S.ρ⁻¹) * S.A = S.G*S.ρ⁻¹*S.G⁻¹*S.ρ*S.G⁻¹ := by
  have H : S.A⁻¹ * S.ρ*S.G*S.ρ⁻¹*S.A = S.G*S.ρ⁻¹*S.G*S.ρ*S.G⁻¹ := by
    unfold Size.A
    rw [G_before_return]
    exact Algebra560.conjugate S.G S.ρ S.v
  have J := congrArg Inv.inv H
  simpa only [mul_inv_rev,inv_inv,mul_assoc] using J

theorem ShortY (S : Size) :
    N S (shortCells S false) = S.A^S.e * (S.G*S.ρ⁻¹*S.G⁻¹*S.ρ*S.G⁻¹) := by
  rw [shortCells,cut,if_neg (by decide),norm_append S,norm_repeat S,
    E_normal,Y_normal,←factorY]
  have p : S.A^S.e = S.A^(S.e-1)*S.A := by
    rw [←pow_succ,Nat.sub_add_cancel (by have := S.e_ge;omega)]
  rw [p]
  group

theorem short_val (S : Size) (i : Fin (S.n+1)) (b : Bool) :
    ((N S (shortCells S b)) i).val =
      if b then Orbit570.effect i.val else Orbit570.effect (Orbit570.D i.val) := by
  have hn : 22≤S.n := by rw [n_eq]; have := S.pos;omega
  have hm : S.n%9=4 := by rw [n_eq]; omega
  have hi : i.val≤S.n := by omega
  cases b
  · rw [ShortY]
    simp only [Equiv.Perm.mul_apply,half,Bool.false_eq_true,if_false]
    change Orbit570.P S.n i.val = _
    rw [Orbit570.P_Q S.n _ hn hi,Orbit570.Q_effect S.n _ hn hm (Orbit570.maxD _ _ hn hi)]
  · rw [ShortX]
    simp only [Equiv.Perm.mul_apply,half,ite_true]
    change Orbit570.Q S.n i.val = _
    exact Orbit570.Q_effect _ _ hn hm hi

theorem long_eq (S : Size) (b : Bool) :
    N S (longCells S b) = S.A^(k S.h) * (N S (shortCells S b)) := by
  have hnum : S.d-2 = k S.h+(S.e-1) := by
    have h1 : 1≤S.e := by have := S.e_ge;omega
    have h2 : S.e<S.d := by
      have hl : 3≤L S.h := by unfold L;have := S.pos;omega
      have h := Nat.mul_le_mul_right (M S.h) hl
      change 3*M S.h≤S.d at h
      change (S.d-1)/2+M S.h<S.d
      unfold M at *
      omega
    change S.d-2 = (S.d-S.e-1)+(S.e-1)
    omega
  simp only [longCells,shortCells,norm_append S,norm_repeat S,E_normal]
  rw [hnum,pow_add,mul_assoc]

theorem paired_val (S : Size) (i : Fin (S.n+1)) (b : Bool) :
    ((N S (pairedCells S b)) i).val =
      Z S.h (Orbit570.D i.val) := by
  unfold pairedCells
  rw [norm_append S,long_eq]
  simp only [Equiv.Perm.mul_apply,A_pow_val,short_val]
  change pow (CycleMap560.A S.n) (k S.h)
      (if !b then Orbit570.effect (if b then Orbit570.effect i.val else Orbit570.effect (Orbit570.D i.val))
        else Orbit570.effect (Orbit570.D (if b then Orbit570.effect i.val else Orbit570.effect (Orbit570.D i.val)))) = _
  unfold Z n
  have he := S.eq
  change S.n=18*S.h+4 at he
  cases b <;> simp [he,Orbit570.effect2,←Orbit570.D_comm]

theorem pair_pow (S : Size) (b : Bool) (q : Nat) (i : Fin (S.n+1)) :
    (((N S (pairedCells S b))^q) i).val =
      pow (fun j => Z S.h (Orbit570.D j)) q i.val := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,paired_val,ih]
    rfl

theorem pair_repeat (S : Size) (b : Bool) :
    (N S (pairedCells S b))^(Paired570.ls S.h*Paired570.ll S.h)=1 := by
  ext i
  rw [pair_pow]
  exact mixed_return S.h i.val S.pos (by unfold n; rw [←n_eq S]; omega)

theorem paired_exclusion (S : Size) (b : Bool)
    {hk : 7≤S.n+1} {p : OverlapPath (S.n+1)} {hp : IsBlockAligned p}
    (seg : BlockAlignedLightSegment hk p hp) :
    ¬CellFactor (S.n-2)
      (repeatedCells (pairedCells S b) (Paired570.ls S.h*Paired570.ll S.h)) seg.deficitString := by
  apply actual_identity_cell_avoidance S.n (by unfold Size.n;omega) p hp seg
  · have hr : 0<Paired570.ls S.h*Paired570.ll S.h := Nat.mul_pos (by unfold Paired570.ls;omega)
      (by unfold Paired570.ll;omega)
    have hx : (pairedCells S b) ≠ [] := by
      cases b <;> simp [pairedCells,shortCells,longCells,cut,Size.Xcells,Size.Ycells,
        completedPair,completedChain]
    cases hq : Paired570.ls S.h * Paired570.ll S.h with
    | zero => omega
    | succ q =>
      simp [repeatedCells,hx]
  · change N S (repeatedCells (pairedCells S b) _) = 1
    rw [norm_repeat S]
    exact pair_repeat S b

#print axioms paired_exclusion
end SuperpermutationLowerBound.Refinement.Literal570
