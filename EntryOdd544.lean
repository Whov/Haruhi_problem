import AlmanacDefs
import GeneralOdd544
namespace EntryOdd544
open SuperpermLowerBounds

def value (g : ℕ) := boundC (3*g+2) (GeneralOdd544.cn g) (GeneralOdd544.bn g) (GeneralOdd544.qn g)
theorem conditional (g : ℕ) (hg : 5≤g) (hCore : LiteralY531.ScalarHit g)
    (hHit : Mixed535.Hit g (PriceOdd544.period g))
    (w : Almanac.Word (3*g+2)) (hw : Almanac.IsSuperpermutation (3*g+2) w) :
    value g ≤ w.length := by
  apply GeneralOdd544.general_bound g hg hCore hHit
  intro p hl hp
  obtain ⟨u,v,h⟩ := hw p hp hl
  exact ⟨u,v,h.symm⟩

