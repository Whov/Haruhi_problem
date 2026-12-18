import General562
import AAction560
import pairs.PeriodicReturns
import pairs.ChunkClassification
import SuperpermutationLowerBound.Refinement.ReturnPeriod
import Algebra560

namespace SuperpermutationLowerBound.Refinement.Return562
open Chart558
open ChainReturns

structure Size where
  h : Nat
  x : Nat
  pos : 1≤h
  eq : x+7=18*h+4

def Size.g (S : Size) := 6*S.h+1
abbrev Size.n (S : Size) := S.x+7
theorem Size.ng (S : Size) : S.n=3*S.g+1 := by
  have := S.eq; unfold Size.n Size.g; omega
def Size.u (S : Size) := onePeriod S.g-1
def Size.v (S : Size) := S.g-1
def Size.e (S : Size) := CycleArithmetic560.exp S.h
def Size.d (S : Size) := CycleArithmetic560.period S.h

def Size.G (S : Size) := cellG S.n (by unfold Size.n;omega)
def Size.ρ (S : Size) := cellRho S.n (by unfold Size.n;omega)
def Size.A (S : Size) := S.ρ * S.G^S.v * S.ρ * S.G^S.u

def Size.Ecells (S : Size) := completedPair S.u S.v
def Size.Xcells (S : Size) := completedPair (S.u-1) S.v
def Size.Ycells (S : Size) := completedPair S.u (S.v-1)

theorem Size.u_ge (S : Size) : 2≤S.u := by
  have hp : 7≤S.g := by have := S.pos; unfold Size.g; omega
  have h := Nat.le_mul_of_pos_right S.g (by omega : 0<2*S.g+1)
  unfold Size.u onePeriod
  omega
theorem Size.v_ge (S : Size) : 6≤S.v := by
  have := S.pos
  unfold Size.v Size.g
  omega
theorem Size.e_ge (S : Size) : 3≤S.e := by
  have := S.pos
  unfold Size.e CycleArithmetic560.exp CycleArithmetic560.M
  omega
theorem Size.d_ge (S : Size) : 3≤S.d := by
  have := S.pos
  have h := Nat.le_mul_of_pos_right (CycleArithmetic560.L S.h)
    (by unfold CycleArithmetic560.M; omega : 0<CycleArithmetic560.M S.h)
  exact le_trans (by unfold CycleArithmetic560.L; omega : 3≤CycleArithmetic560.L S.h) h
abbrev N (S : Size) := cellNormalization S.n (by unfold Size.n; omega)

theorem E_normal (S : Size) : N S S.Ecells=S.A :=
  completedPair_normalization S.n _ S.u S.v (by have := S.u_ge;omega) (by have := S.v_ge;omega)

theorem X_normal (S : Size) : N S S.Xcells=S.A*S.G⁻¹ := by
  rw [Size.Xcells]
  unfold N
  rw [completedPair_normalization S.n _ (S.u-1) S.v
    (by have := S.u_ge;omega) (by have := S.v_ge;omega)]
  have H : S.G^S.u=S.G^(S.u-1)*S.G := by rw [←pow_succ,Nat.sub_add_cancel (by have := S.u_ge;omega : 1≤S.u)]
  change S.ρ*S.G^S.v*S.ρ*S.G^(S.u-1) = S.A*S.G⁻¹
  rw [Size.A,H]
  simp [mul_assoc]

theorem Y_normal (S : Size) : N S S.Ycells=S.ρ*S.G⁻¹*S.ρ⁻¹*S.A := by
  rw [Size.Ycells]
  unfold N
  rw [completedPair_normalization S.n _ S.u (S.v-1)
    (by have := S.u_ge;omega) (by have := S.v_ge;omega)]
  exact Algebra560.less_second S.G S.ρ S.u S.v (by have := S.v_ge;omega)

theorem G_before_return (S : Size) : S.G^S.u=S.G⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [←pow_succ,Size.u,Nat.sub_add_cancel (by have := S.u_ge; unfold Size.u at this;omega)]
  have hp := cellG_pow_period S.n (by unfold Size.n; omega)
  have he : period S.n=onePeriod S.g := by
    rw [S.ng]
    have hm : (3*S.g+1)%3=1 := by omega
    have hd : (3*S.g+1)/3=S.g := by omega
    simp [period,onePeriod,hm,hd]
  simpa only [Size.G,he] using hp

private theorem G_repeat_val (S : Size) (k : Nat) (i : Fin (S.n+1)) :
    ((S.G^k) i).val = Chart558.pow (Coord560.GF S.n) k i.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    change Coord560.GF S.n (((S.G^k) i).val) = _
    rw [ih]
    rfl

theorem A_val (S : Size) (i : Fin (S.n+1)) :
    (S.A i).val = CycleMap560.A S.n i.val := by
  rw [Size.A,G_before_return]
  simp only [Equiv.Perm.mul_apply]
  change Coord560.RF S.n (((S.G^S.v) (S.ρ (S.G⁻¹ i))).val) = _
  rw [G_repeat_val]
  change _ = CycleMap560.A S.n i.val
  exact AAction560.action S.g S.n i.val (by unfold Size.g;have := S.pos;omega) S.ng (by have := i.isLt;omega)

theorem A_pow_val (S : Size) (k : Nat) (i : Fin (S.n+1)) :
    ((S.A^k) i).val = Chart558.pow (CycleMap560.A S.n) k i.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,A_val,ih]
    rfl

theorem half (S : Size) (i : Fin (S.n+1)) :
    ((S.A^S.e) i).val = CycleMap560.B S.n i.val := by
  rw [A_pow_val]
  have helper (j : Nat) (hj : j≤S.n) :
      Chart558.pow (CycleMap560.A S.n) S.e j=CycleMap560.B S.n j := by
    unfold Size.e
    rw [show S.n=18*S.h+4 from S.eq] at *
    exact General562.half_power S.h j S.pos hj
  exact helper i.val (by have := i.isLt;omega)

theorem full (S : Size) : S.A^S.d=1 := by
  ext i
  rw [A_pow_val]
  change _ = i.val
  have helper (j : Nat) (hj : j≤S.n) :
      Chart558.pow (CycleMap560.A S.n) S.d j=j := by
    unfold Size.d
    rw [show S.n=18*S.h+4 from S.eq] at *
    exact General562.full_period S.h j S.pos hj
  exact helper i.val (by have := i.isLt;omega)

#print axioms half
#print axioms full
end SuperpermutationLowerBound.Refinement.Return562
