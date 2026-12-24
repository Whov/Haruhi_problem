import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_cegar_3 : checkRangeAux 284 (checkCegar cert) 78 = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
