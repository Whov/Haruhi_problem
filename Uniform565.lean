import Entry565
import Apply536
import Arith536
import Compare565
namespace Uniform565
theorem checked (h : Nat) (hh : 3≤h) (w : Almanac.Word (3*(2*h)+2))
    (hw : Almanac.IsSuperpermutation (3*(2*h)+2) w) :
    Entry565.value (2*h) ≤ w.length := by
  have hx := Uniform536.even_hit_of h hh (Group536.even_of h hh (fun i hi => Arith536.main h i hh hi))
  have hs : LiteralY531.ScalarHit (2*h) := by
    intro i hi
    exact FourY531.core _ _ (by omega) (by omega) hi
  exact Entry565.conditional (2*h) (by omega) hs hx w hw

theorem strictly_better (h : Nat) (hh : 3≤h) :
    Entry543.value (2*h) < Entry565.value (2*h) := Compare565.strict (2*h) (by omega)
#print axioms checked
#print axioms strictly_better
end Uniform565
