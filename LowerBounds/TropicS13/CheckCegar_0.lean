import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_cegar_0 : checkRangeAux 0 (checkCegar cert) 128 = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
