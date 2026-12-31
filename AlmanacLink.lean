import AlmanacDefs
import Final137

namespace Priced

/-- The bound in the form of the Almanac. -/
theorem almanac_lower_46137 : Almanac.LowerBoundAt 8 46137 := by
  intro w h
  apply lower_46137 w
  intro p hp hn
  obtain ⟨u, v, he⟩ := h p hn hp
  exact ⟨u, v, he.symm⟩

end Priced
