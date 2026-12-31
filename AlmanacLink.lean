import AlmanacDefs
import Final136

namespace Priced

/-- The bound in the form of the Almanac. -/
theorem almanac_lower_46136 : Almanac.LowerBoundAt 8 46136 := by
  intro w h
  apply lower_46136 w
  intro p hp hn
  obtain ⟨u, v, he⟩ := h p hn hp
  exact ⟨u, v, he.symm⟩

end Priced
