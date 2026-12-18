import SuperpermutationLowerBound.Refinement.ReturnMaps
namespace Algebra560
theorem group_cancel {α : Type*} [Group α] (G A : α) (r : ℕ)
    (hr : 0 < r) (ret : A^r = 1) :
    G * A^(r-1) * (A * G⁻¹) = 1 := by
  calc
    _ = G * (A^(r-1) * A) * G⁻¹ := by simp [mul_assoc]
    _ = G * A^r * G⁻¹ := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤r)]
    _ = 1 := by simp [ret]

theorem less_second {H : Type*} [Group H] (G ρ : H) (u v : ℕ) (hv : 1 ≤ v) :
    ρ * G^(v-1) * ρ * G^u = ρ * G⁻¹ * ρ⁻¹ * (ρ * G^v * ρ * G^u) := by
  have E : G^v = G^(v-1)*G := by rw [←pow_succ,Nat.sub_add_cancel hv]
  rw [E]
  have comm : G⁻¹ * (G^(v-1)*G) = G^(v-1) := by group
  calc
    _ = ρ * (G⁻¹ * (G^(v-1)*G)) * ρ * G^u := by rw [comm]
    _ = _ := by group

theorem conjugate {H : Type*} [Group H] (G ρ : H) (v : ℕ) :
    (ρ * G^v * ρ * G⁻¹)⁻¹ * ρ * G * ρ⁻¹ * (ρ * G^v * ρ * G⁻¹) =
      G * ρ⁻¹ * G * ρ * G⁻¹ := by
  group

theorem y_return {H : Type*} [Group H] (G ρ : H) (u v r : ℕ)
    (hv : 1 ≤ v) (hr : 0 < r) (period : G^(u+1)=1)
    (ret : (ρ * G^v * ρ * G^u)^r=1) :
    ((ρ * G^v * ρ * G^u)^(r-1) * (ρ * G^(v-1) * ρ * G^u))⁻¹ =
      G * ρ⁻¹ * G * ρ * G⁻¹ := by
  let A := ρ * G^v * ρ * G^u
  have hA : A^(r-1) = A⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤r)]
    exact ret
  change (A^(r-1) * (ρ * G^(v-1) * ρ * G^u))⁻¹ = _
  rw [hA,less_second G ρ u v hv]
  change (A⁻¹ * (ρ * G⁻¹ * ρ⁻¹ * A))⁻¹ = _
  have E : G^u = G⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    rwa [←pow_succ]
  calc
    _ = A⁻¹ * ρ * G * ρ⁻¹ * A := by group
    _ = _ := by dsimp [A]; rw [E]; exact conjugate _ _ _


#print axioms group_cancel
#print axioms y_return
end Algebra560
