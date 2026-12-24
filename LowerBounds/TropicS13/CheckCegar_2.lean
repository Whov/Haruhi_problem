import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_cegar_2 : checkRangeAux 212 (checkCegar cert) 72 = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
