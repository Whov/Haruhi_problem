import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_cegar_5 : checkRangeAux 430 (checkCegar cert) 80 = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
