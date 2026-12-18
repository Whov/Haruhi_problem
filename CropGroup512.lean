import Mathlib.Tactic
namespace CropGroup512
variable {G : Type*} [Group G]
def s (z r : G) := z⁻¹*z⁻¹*z⁻¹*r⁻¹*r⁻¹*z
def l (z r : G) := z*s z r
def a (z r : G) := (l z r)⁻¹*(l z r)⁻¹*s z r
def b (z r w : G) := w*s z r
def e (z r w : G) := a z r*b z r w
def u (z r : G) := r⁻¹*r⁻¹*l z r
def q (z r : G) := z*r⁻¹*r⁻¹*z⁻¹*r*r

theorem predecessor (z r w : G) :
    z*u z r*((l z r)⁻¹*b z r w)*(e z r w)⁻¹*(e z r w)⁻¹*a z r*w*z⁻¹*z⁻¹*z⁻¹ =
      q z r*q z r*r⁻¹*r⁻¹ := by
  unfold u e a b l s q
  group <;> (simp only [zpow_neg, zpow_two, mul_inv_rev]; group)

theorem mixed (z r : G) (k : Nat) :
    u z r*b z r ((l z r)^k)*(e z r ((l z r)^k))⁻¹*(e z r ((l z r)^k))⁻¹*a z r*((l z r)⁻¹*b z r ((l z r)^k)) =
      r⁻¹*r⁻¹*z⁻¹*(q z r)⁻¹*(q z r)⁻¹*z*r⁻¹*r⁻¹ := by
  -- Parenthesize the power as the third argument of b and e.
  unfold e a b
  group <;> (unfold u l s q; group <;> (simp only [zpow_neg, zpow_two, mul_inv_rev]; group))

theorem reductions (z r : G) (k : Nat) (hq : q z r*q z r=1) :
    let w := (l z r)^k
    (z*u z r*((l z r)⁻¹*b z r w)*(e z r w)⁻¹*(e z r w)⁻¹*a z r*w*z⁻¹*z⁻¹*z⁻¹ = r⁻¹*r⁻¹)
    ∧
    (u z r*b z r w*(e z r w)⁻¹*(e z r w)⁻¹*a z r*((l z r)⁻¹*b z r w) = r⁻¹*r⁻¹*r⁻¹*r⁻¹) := by
  dsimp only
  constructor
  · rw [predecessor,hq,one_mul]
  · have hi := congrArg (fun x : G => x⁻¹) hq
    simp only [mul_inv_rev,inv_one] at hi
    rw [mixed]
    -- Regroup only around the two adjacent copies.
    calc
      _ = r⁻¹*r⁻¹*z⁻¹*((q z r)⁻¹*(q z r)⁻¹)*z*r⁻¹*r⁻¹ := by group
      _ = _ := by rw [hi]; group

#print axioms predecessor
#print axioms mixed
#print axioms reductions
end CropGroup512
