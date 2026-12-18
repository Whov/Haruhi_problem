import FixedHeld447
open Function
namespace Geometry448
open FixedHeld447

theorem adv_get {α : Type} (D d : Nat) (p : List α) (hp : p.length = D+1)
    (hD : 3 ≤ D) (hd : d ≤ D) (j : Nat) (hj : j ≤ D) :
    (advance p d)[j]'(by rw [advance_length,hp]; omega) =
      p[((if j < D-1 then j+2 else D-j) + (D-d)) % (D+1)]'(Nat.lt_of_lt_of_eq
        (Nat.mod_lt _ (by omega)) hp.symm) := by
  unfold advance rotateToSeam
  let q := p.rotate (p.length-1-d)
  have hq : q.length = D+1 := by simpa [q] using hp
  change (q.drop 2 ++ (q.take 2).reverse)[j]'_ = _
  have hdq : (q.drop 2).length = D-1 := by simp [hq] <;> omega
  have htq : (q.take 2).length = 2 := by simp [hq] <;> omega
  by_cases h : j < D-1
  · rw [List.getElem_append_left (by omega), List.getElem_drop]
    simp only [h, ite_true, q, List.getElem_rotate]
    congr 1
    rw [hp]
    congr 1
    omega
  · rw [List.getElem_append_right (by omega), List.getElem_reverse, List.getElem_take]
    simp only [h, ite_false, hdq, htq, q, List.getElem_rotate]
    congr 1
    rw [hp]
    congr 1
    omega

def left (D m i : Nat) := if i = D then D else (i+D-m%D)%D
def swing (D i : Nat) := if i=D then 0 else if i=D-2 then D else if i=D-1 then D-1 else i+1

theorem left_range (D m i : Nat) (hD : 3 ≤ D) (hi : i ≤ D) :
    left D m i ≤ D := by
  unfold left
  split
  · rfl
  · exact Nat.le_of_lt (Nat.mod_lt _ (by omega))

theorem swing_range (D i : Nat) (hi : i ≤ D) : swing D i ≤ D := by unfold swing; split_ifs <;> omega

theorem step0 {α : Type} (D : Nat) (p : List α) (hp : p.length=D+1)
    (hD : 3 ≤ D) (i : Nat) (hi : i ≤ D) :
    (advance p 0)[left D 1 i]'(by rw [advance_length,hp]; exact Nat.lt_succ_of_le (left_range _ _ _ hD hi)) =
      p[i]'(by omega) := by
  rw [adv_get D 0 p hp hD (by omega) _ (left_range _ _ _ hD hi)]
  have hm : 1%D = 1 := Nat.mod_eq_of_lt (by omega)
  have hl : left D 1 i = if i=D then D else if i=0 then D-1 else i-1 := by
    unfold left
    rw [hm]
    split_ifs <;> (try first | rfl | (rw [Nat.mod_eq_of_lt (by omega)]; omega) |
      (rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
  congr 1
  rw [hl]
  split_ifs <;> (try first | omega | (rw [Nat.mod_eq_of_lt (by omega)]; omega) |
      (rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega))

theorem step2 {α : Type} (D : Nat) (p : List α) (hp : p.length=D+1)
    (hD : 3 ≤ D) (i : Nat) (hi : i ≤ D) :
    (advance p 2)[swing D i]'(by rw [advance_length,hp]; exact Nat.lt_succ_of_le (swing_range _ _ hi)) =
      p[i]'(by omega) := by
  rw [adv_get D 2 p hp hD (by omega) _ (swing_range _ _ hi)]
  congr 1
  unfold swing
  split_ifs <;> (try first | omega | (rw [Nat.mod_eq_of_lt (by omega)]; omega) |
     (rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega))

def orbit (D m i : Nat) := if i=D then D else (i + m*(D-1))%D

theorem orb_range (D m i : Nat) (hD : 3 ≤ D) : orbit D m i ≤ D := by
  unfold orbit
  split
  · rfl
  · exact Nat.le_of_lt (Nat.mod_lt _ (by omega))

theorem orb0 (D i : Nat) (hi : i ≤ D) : orbit D 0 i = i := by
  unfold orbit
  split_ifs with h
  · exact h.symm
  · simpa using Nat.mod_eq_of_lt (by omega : i < D)

theorem orb_succ (D m i : Nat) (hD : 3 ≤ D) : orbit D (m+1) i = left D 1 (orbit D m i) := by
  by_cases h : i=D
  · simp [orbit,left,h]
  have hmod := Nat.mod_lt (i+m*(D-1)) (by omega : 0<D)
  have h1 : 1%D=1 := Nat.mod_eq_of_lt (by omega)
  have hne : (i+m*(D-1))%D ≠ D := by omega
  simp only [orbit,left,h,hne,h1,ite_false]
  rw [show (i+m*(D-1))%D+D-1=(i+m*(D-1))%D+(D-1) by omega,
    Nat.mod_add_mod, Nat.add_mul]
  congr 1
  omega

theorem iterate0_len {α : Type} (p : List α) (m : Nat) :
    ((fun q => advance q 0)^[m] p).length = p.length := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',advance_length,ih]

theorem iterate0_get {α : Type} (D m : Nat) (p : List α) (hp : p.length=D+1)
    (hD : 3 ≤ D) (i : Nat) (hi : i ≤ D) :
    ((fun q => advance q 0)^[m] p)[orbit D m i]'(by
      rw [iterate0_len,hp]
      exact Nat.lt_succ_of_le (orb_range _ _ _ hD)) = p[i]'(by omega) := by
  induction m with
  | zero => simp [orb0 _ _ hi]
  | succ m ih =>
    have hq : ((fun q => advance q 0)^[m] p).length = D+1 := (iterate0_len p m).trans hp
    simp only [Function.iterate_succ_apply',orb_succ _ _ _ hD]
    rw [step0 D _ hq hD _ (orb_range _ _ _ hD)]
    exact ih

theorem orbit_long (D i : Nat) (hD : 3 ≤ D) :
    orbit D (D-2) i = if i=D then D else (i+2)%D := by
  have hm : (D-2)*(D-1) = 2 + (D-3)*D := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD
    rw [show 3+k-2=k+1 by omega, show 3+k-1=k+2 by omega, show 3+k-3=k by omega]
    ring
  simp [orbit,hm,←Nat.add_assoc,Nat.add_mul_mod_self_right]

end Geometry448
