import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_cegar_1 : checkRangeAux 128 (checkCegar cert) 84 = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
