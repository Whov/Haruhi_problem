import AlmanacDefs
import General565
import Hit535
namespace Entry565
open SuperpermLowerBounds

def value (g : ℕ) := boundC (3*g+2) (General565.cn g) (General565.bn g) (General565.qn g)

theorem conditional (g : ℕ) (hg : 5≤g) (hCore : LiteralY531.ScalarHit g)
    (hX : Fast535.Hit g (Price534.period g))
    (w : Almanac.Word (3*g+2)) (hw : Almanac.IsSuperpermutation (3*g+2) w) :
    value g ≤ w.length := by
  apply General565.general_bound g hg hCore hX
  intro p hl hp
  obtain ⟨u,v,h⟩ := hw p hp hl
  exact ⟨u,v,h.symm⟩

#print axioms conditional
end Entry565
