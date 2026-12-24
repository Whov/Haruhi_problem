import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_cegar_4 : checkRangeAux 362 (checkCegar cert) 68 = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
