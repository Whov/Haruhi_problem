import Short511

open Function
namespace Inverse511
open Geometry448 Assembly448 Period448 Short511

def fi (D i : Nat) := swing D (orbit D (D-2) i)

theorem near_return (g i : Nat) (hg : 4≤g) (hi : i≤3*g) :
    ((f (3*g))^[g*(2*g+1)-2]) i = fi (3*g) (fi (3*g) i) := by
  have hD : 6 ≤ 3*g := by omega
  let k := g*(2*g+1)-2
  have hP : period g 2 = k+1+1 := by
    simp [period,A,B,k]
    have hp : 2 ≤ g*(2*g+1) := le_trans (by omega : 2≤g) (Nat.le_mul_of_pos_right _ (by omega))
    rw [Nat.mul_comm (2*g+1) g]
    omega
  have h0 := cycle_period g 2 i (by omega) (by decide) (by omega : i ≤ 3*g+2-2)
  rw [hP,show 3*g+2-2=3*g by omega] at h0
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at h0
  have hki := iterate_f_range (3*g) k i hD hi
  have hki' := f_range _ _ hD hki
  have hs := congrArg (fun x => fi (3*g) (fi (3*g) x)) h0
  simpa only [fi,rightInv (3*g) _ hD hki',rightInv (3*g) _ hD hki] using hs

#print axioms near_return
end Inverse511
