import Mathlib.Tactic
namespace Algebra512
variable {G : Type*} [Group G]
def e (a b : G) := a*b
def gx (l a b : G) := (e a b)⁻¹ * (e a b)⁻¹ * (l⁻¹ * e a b)
def gy (l a b : G) := (e a b)⁻¹ * (e a b)⁻¹ * (a * l⁻¹ * b)

theorem conjugate_X (l a b : G) :
    e a b * gx l a b * (e a b)⁻¹ = (e a b)⁻¹ * l⁻¹ := by
  unfold gx e
  group

theorem conjugate_Y (l a b : G) :
    e a b * gy l a b * (e a b)⁻¹ = (e a b)⁻¹ * a * l⁻¹ * a⁻¹ := by
  unfold gy e
  group

theorem transferReturn (x e c : G) (k : ℕ)
    (h : e*x*e⁻¹ = c) (hc : c^k=1) : x^k=1 := by
  have hx : x=e⁻¹*c*e := by rw [← h]; group
  suffices hs : x^k=e⁻¹*c^k*e by rw [hs,hc]; group
  clear hc
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ x,pow_succ c,ih]
    nth_rw 1 [hx]
    group

-- The X predecessor crop cancels the entire maximal-pair segment.
theorem xPredecessor (z v s a b : G) :
    (v*s) * ((z*s)⁻¹ * e a b) * (e a b)⁻¹ = v*z⁻¹ := by
  unfold e
  group

-- The mixed crop factors through the simplified Y defect chart.
theorem mixedCrop (u l a b : G) :
    u*b * ((e a b)⁻¹*(e a b)⁻¹) * a * (l⁻¹*b) =
      u*a⁻¹ * ((e a b)⁻¹*a*l⁻¹*a⁻¹) * e a b := by
  unfold e
  group

#print axioms xPredecessor
#print axioms mixedCrop
#print axioms conjugate_X
#print axioms conjugate_Y
#print axioms transferReturn
end Algebra512
