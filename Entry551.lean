import Portfolio551
import Gate16_551
namespace Entry551
noncomputable def lower (n : ℕ) : ℕ :=
  if n=15 then 1401154861078 else if n=16 then 22318554324981 else Portfolio551.lower n

def Claim : Prop := ∀ n : ℕ, 15≤n → Almanac.LowerBoundAt n (lower n)

theorem checked : Claim := by
  intro n hn
  by_cases h15 : n=15
  · subst n
    exact Portfolio551.extra15
  by_cases h16 : n=16
  · subst n
    exact Gate16_551.word16
  simpa only [lower,if_neg h15,if_neg h16] using Portfolio551.checked n (by omega)

theorem strict (n : ℕ) (hn : 15≤n) : GeneralThree.secondBound n < lower n := by
  by_cases h15 : n=15
  · subst n
    change _ < 1401154861078
    rw [Old551.old15]
    decide
  by_cases h16 : n=16
  · subst n
    change _ < 22318554324981
    rw [Old551.old16]
    decide
  simpa only [lower,if_neg h15,if_neg h16] using Portfolio551.strict n (by omega)

theorem gain16 : GeneralThree.secondBound 16 + 148 = lower 16 := by
  rw [Old551.old16]
  rfl

#print axioms checked
#print axioms strict
#print axioms gain16
end Entry551
