import Geometry448
import Period448

namespace Assembly448
open Function Period448 Geometry448 FixedHeld447

def long (D : Nat) {α : Type} (p : List α) :=
  advance ((fun q => advance q 0)^[D-2] p) 2

theorem long_len (D : Nat) {α : Type} (p : List α) : (long D p).length = p.length := by
  rw [long,advance_length,iterate0_len]

theorem f_range (D i : Nat) (hD : 6 ≤ D) (hi : i ≤ D) : f D i ≤ D := by
  rw [f_small _ _ (by omega) hi]
  split_ifs <;> omega

theorem rightInv (D i : Nat) (hD : 6 ≤ D) (hi : i ≤ D) :
    swing D (orbit D (D-2) (f D i)) = i := by
  rw [orbit_long _ _ (by omega), f_small _ _ (by omega) hi]
  unfold swing
  split_ifs <;>
    (try first | omega | (simp only [Nat.mod_eq_of_lt (by omega : D-4+2<D)] at *; omega))
  all_goals
    try rw [Nat.mod_eq_of_lt (by omega)] at *
    try rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at *
    omega

theorem long_get (D j : Nat) {α : Type} (p : List α) (hp : p.length=D+1)
    (hD : 6 ≤ D) (hj : j ≤ D) :
    (long D p)[j]'(by rw [long_len,hp]; omega) = p[f D j]'(by
      rw [hp]; exact Nat.lt_succ_of_le (f_range _ _ hD hj)) := by
  have h1 := iterate0_get D (D-2) p hp (by omega) (f D j) (f_range D j hD hj)
  have hq := (iterate0_len p (D-2)).trans hp
  have h2 := step2 D _ hq (by omega) _ (orb_range D (D-2) (f D j) (by omega))
  have hh := h2.trans h1
  simpa only [rightInv D j hD hj, long] using hh

theorem iterate_long_len (D m : Nat) {α : Type} (p : List α) :
    ((long D)^[m] p).length = p.length := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',long_len,ih]

theorem iterate_f_range (D m j : Nat) (hD : 6 ≤ D) (hj : j ≤ D) :
    ((f D)^[m]) j ≤ D := by
  induction m with
  | zero => exact hj
  | succ m ih => rw [Function.iterate_succ_apply']; exact f_range _ _ hD ih

theorem iterate_long_get (D m j : Nat) {α : Type} (p : List α) (hp : p.length=D+1)
    (hD : 6 ≤ D) (hj : j ≤ D) :
    ((long D)^[m] p)[j]'(by rw [iterate_long_len,hp]; omega) =
      p[((f D)^[m]) j]'(by rw [hp]; exact Nat.lt_succ_of_le (iterate_f_range _ _ _ hD hj)) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply' (long D), Function.iterate_succ_apply (f D)]
    rw [long_get D _ _ ((iterate_long_len _ _ _).trans hp) hD hj]
    exact ih _ (f_range _ _ hD hj)

theorem long_return (g r : Nat) {α : Type} (p : List α)
    (hp : p.length=3*g+r-2+1) (hg : 3 ≤ g) (hr : r < 3) :
    ((long (3*g+r-2))^[period g r]) p = p := by
  apply List.ext_getElem (iterate_long_len _ _ _)
  intro i h1 h2
  have hi : i ≤ 3*g+r-2 := by omega
  simpa only [cycle_period g r i hg hr hi] using
    (iterate_long_get (3*g+r-2) (period g r) i p hp (by omega) hi)

#print axioms long_return

theorem raw_zeros {α : Type} (m : Nat) (p : List α) :
    walk p (List.replicate m 0) = ((fun q => advance q 0)^[m]) p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    simp only [walk, List.replicate_succ, List.foldl_cons] at *
    rw [ih,Function.iterate_succ_apply]
    
theorem long_raw (D : Nat) {α : Type} (p : List α) :
    long D p = walk p (List.replicate (D-2) 0 ++ [2]) := by
  unfold long
  rw [←raw_zeros]
  simp [walk,List.foldl_append]

theorem raw_repeated {α : Type} (p : List α) (D m : Nat) :
    walk p ((List.replicate m (List.replicate (D-2) 0 ++ [2])).flatten) =
      ((long D)^[m]) p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ,List.flatten_cons]
    rw [show ∀ {α : Type} (p : List α) (a b : List Nat), walk p (a ++ b) = walk (walk p a) b by
      intros; simp [walk,List.foldl_append]]
    rw [←long_raw,ih,Function.iterate_succ_apply]

theorem literal_return (g r : Nat) {α : Type} (p : List α)
    (hp : p.length=3*g+r-2+1) (hg : 3 ≤ g) (hr : r < 3) :
    walk p (List.replicate (period g r)
      (List.replicate (3*g+r-2-2) 0 ++ [2])).flatten = p := by
  rw [raw_repeated, long_return g r p hp hg hr]

#print axioms literal_return
end Assembly448
