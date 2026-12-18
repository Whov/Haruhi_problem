import Defect464
import Literal470

open Function
namespace Short511
open Geometry448 Assembly448 Defect464 Period448 Literal470 FixedHeld447

def si (D j : Nat) : Nat :=
  if j=0 then D else if j=D then D-5 else if j=D-1 then D-4
  else if j<4 then j+D-4 else j-4

theorem si_range (D j : Nat) (hD : 8 ≤ D) (hj : j ≤ D) : si D j ≤ D := by
  unfold si
  split_ifs <;> omega

theorem orbit_short (D i : Nat) (hD : 4 ≤ D) :
    orbit D (D-3) i = if i=D then D else (i+3)%D := by
  have hm : (D-3)*(D-1) = 3 + (D-4)*D := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD
    rw [show 4+k-3=k+1 by omega,show 4+k-1=k+3 by omega,show 4+k-4=k by omega]
    ring
  simp [orbit,hm,←Nat.add_assoc,Nat.add_mul_mod_self_right]

theorem shortRightInv (D j : Nat) (hD : 8 ≤ D) (hj : j ≤ D) :
    swing D (orbit D (D-3) (si D j)) = j := by
  rw [orbit_short _ _ (by omega)]
  unfold si swing
  split_ifs <;>
    (try first | omega | (simp only [Nat.mod_eq_of_lt (by omega : D-5+3<D)] at *; omega))
  all_goals
    try rw [Nat.mod_eq_of_lt (by omega)] at *
    try rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at *
    omega

theorem short_get (D j : Nat) {α : Type} (p : List α) (hp : p.length=D+1)
    (hD : 8 ≤ D) (hj : j ≤ D) :
    (walk p (shortWord D))[j]'(by rw [walk_len,hp]; omega) =
      p[si D j]'(by rw [hp]; have := si_range D j hD hj; omega) := by
  have h1 := iterate0_get D (D-3) p hp (by omega) (si D j) (si_range D j hD hj)
  have hq := (iterate0_len p (D-3)).trans hp
  have h2 := step2 D _ hq (by omega) _ (orb_range D (D-3) (si D j) (by omega))
  have hh := h2.trans h1
  have he : walk p (shortWord D) = advance ((fun q => advance q 0)^[D-3] p) 2 := by
    rw [shortWord,walk_app,raw_zeros]
    rfl
  simpa only [he,shortRightInv D j hD hj] using hh

#print axioms short_get
def pi (D m j : Nat) := ((f D)^[m]) (si D j)

theorem pi_range (D m j : Nat) (hD : 8≤D) (hj : j≤D) : pi D m j ≤ D :=
  iterate_f_range D m _ (by omega) (si_range D j hD hj)

theorem piece_get (D m j : Nat) {α : Type} (p : List α) (hp : p.length=D+1)
    (hD : 8 ≤ D) (hj : j ≤ D) :
    (walk p (repeated (longWord D) m ++ shortWord D))[j]? = p[pi D m j]? := by
  rw [walk_app]
  have hlen := (walk_len p (repeated (longWord D) m)).trans hp
  rw [List.getElem?_eq_getElem (by rw [walk_len,hlen]; omega)]
  rw [short_get D j _ hlen hD hj, ← List.getElem?_eq_getElem (by rw [hlen]; have := si_range D j hD hj; omega)]
  unfold repeated longWord
  rw [raw_repeated,List.getElem?_eq_getElem (by rw [iterate_long_len,hp]; have := si_range D j hD hj; omega)]
  rw [List.getElem?_eq_getElem (by rw [hp]; have := pi_range D m j hD hj; omega)]
  exact congrArg some (iterate_long_get D m _ p hp (by omega) (si_range D j hD hj))

theorem pair_get (g j : Nat) {α : Type} (p : List α) (hp : p.length=3*g+1)
    (hg : 4 ≤ g) (hj : j ≤ 3*g) :
    (walk p (PeriodTable464.E g))[j]? =
      p[pi (3*g) (g*(2*g+1)-2) (pi (3*g) (g-2) j)]? := by
  unfold PeriodTable464.E PeriodTable464.A PeriodTable464.B
  rw [walk_app,piece_get (3*g) (g-2) j _ ((walk_len _ _).trans hp) (by omega) hj]
  exact piece_get (3*g) _ _ p hp (by omega) (pi_range _ _ _ (by omega) hj)

#print axioms pair_get
end Short511
