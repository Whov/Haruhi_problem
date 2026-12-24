import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_forb2_0 : checkRangeAux 0 (checkForb2Sym cert) 24 = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
