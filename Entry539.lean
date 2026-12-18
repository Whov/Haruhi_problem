import AlmanacDefs
import General539
import PathTable531
import Entry534
namespace Entry539
open SuperpermLowerBounds
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def value (g : ℕ) := boundC (3*g+2) (General539.cn g) (General539.bn g) (General539.qn g)

theorem conditional (g : ℕ) (hg : 5≤g) (hCore : LiteralY531.ScalarHit g)
    (hHit : Family538.Hit g (Price539.period g))
    (w : Almanac.Word (3*g+2)) (hw : Almanac.IsSuperpermutation (3*g+2) w) :
    value g ≤ w.length := by
  apply General539.general_bound g hg hCore hHit
  intro p hl hp
  obtain ⟨u,v,h⟩ := hw p hp hl
  exact ⟨u,v,h.symm⟩

theorem core (g : ℕ) (hg : 6≤g) : LiteralY531.ScalarHit g := by
  intro i hi
  exact FourY531.core _ _ (by omega) (by omega) hi

#print axioms conditional
end Entry539
