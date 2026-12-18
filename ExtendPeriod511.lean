import Actual514

open Function
namespace ExtendPeriod511
open Chart511

theorem range (D i : Nat) (hD : 12≤D) (hi : i≤D) : Eidx D i ≤ D := by
  unfold Eidx
  split_ifs <;> omega

def onFin (D : Nat) (hD : 12≤D) (i : Fin (D+1)) : Fin (D+1) :=
  ⟨Eidx D i, Nat.lt_succ_of_le (range D i hD (Nat.le_of_lt_succ i.isLt))⟩

theorem inj (D : Nat) (hD : 12≤D) (hm : D%3=0) : Injective (onFin D hD) := by
  obtain ⟨g,rfl⟩ := Nat.dvd_of_mod_eq_zero hm
  intro x y he
  have hx := Actual514.e_chart g (by omega) x
  have hy := Actual514.e_chart g (by omega) y
  have h := congrArg Fin.val he
  change Eidx (3*g) x.val = Eidx (3*g) y.val at h
  apply (CropGroup512.e (Index513.Z (3*g)) (Index513.R (3*g))
    ((CropGroup512.l (Index513.Z (3*g)) (Index513.R (3*g)))^(g-2))).injective
  apply Fin.ext
  rw [hx,hy,h]

def edge (D : Nat) (x : Fin (D+1)) : Prop :=
  (x:Nat)<3 ∨ D-6 ≤ (x:Nat)

theorem reaches (D : Nat) (hD : 12≤D) (x : Fin (D+1)) :
    ∃ k, edge D ((onFin D hD)^[k] x) := by
  by_cases hx : edge D x
  · exact ⟨0,hx⟩
  · have h1 : 3 ≤ (x:Nat) := by unfold edge at hx; omega
    have h2 : (x:Nat) < D-6 := by unfold edge at hx; omega
    have h3 : (x:Nat) < (onFin D hD x : Nat) := by
      change _ < Eidx D x
      rw [interior h1 h2]
      split_ifs <;> omega
    obtain ⟨k,hk⟩ := reaches D hD (onFin D hD x)
    exact ⟨k+1,by simpa only [Function.iterate_succ_apply] using hk⟩
termination_by D - x.val
decreasing_by
  have hy := (onFin D hD x).isLt
  have hx0 := x.isLt
  omega

theorem period_from_edges (D : Nat) (hD : 12≤D) (hm : D%3=0) (P : Nat)
    (h : ∀ x : Fin (D+1), edge D x → (onFin D hD)^[P] x = x)
    (x : Fin (D+1)) : (onFin D hD)^[P] x = x := by
  obtain ⟨k,hk⟩ := reaches D hD x
  apply (inj D hD hm).iterate k
  calc
    _ = (onFin D hD)^[k+P] x := (Function.iterate_add_apply _ _ _ _).symm
    _ = (onFin D hD)^[P+k] x := by rw [Nat.add_comm k P]
    _ = _ := (Function.iterate_add_apply _ _ _ _).trans (h _ hk)

#print axioms inj
#print axioms period_from_edges
end ExtendPeriod511
