import ChartTransfer513
namespace ChartBridge513
open Index513 Defects513

local notation "ZZ" g => Z (3*g)
local notation "RR" g => R (3*g)
local notation "LL" g => CropGroup512.l (ZZ g) (RR g)
local notation "WW" g => (LL g)^(g-2)
local notation "AA" g => CropGroup512.a (ZZ g) (RR g)
local notation "EE" g => CropGroup512.e (ZZ g) (RR g) (WW g)

theorem check_X (g : Nat) (x : Fin (3*g+1) → Fin (3*g+1))
    (h : ∀ i, (EE g) (x i) = (LL g)⁻¹ i) : ∀ i, CX g i=x i := by
  intro i
  apply (EE g).injective
  rw [h]
  have he : (EE g)*(CX g)=(LL g)⁻¹ := by unfold CX; group
  rw [←Equiv.Perm.mul_apply,he]

theorem check_Y (g : Nat) (y : Fin (3*g+1) → Fin (3*g+1))
    (h : ∀ i, (EE g) (y ((AA g) i)) = (AA g) ((LL g)⁻¹ i)) :
    ∀ i, CY g i=y i := by
  intro i
  obtain ⟨j,rfl⟩ := (AA g).surjective i
  apply (EE g).injective
  rw [h]
  have he : (EE g)*(CY g)*(AA g)=(AA g)*(LL g)⁻¹ := by unfold CY; group
  rw [←Equiv.Perm.mul_apply,←Equiv.Perm.mul_apply,he]
  rfl

#print axioms check_X
#print axioms check_Y
end ChartBridge513
