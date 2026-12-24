import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_cegar_7 : checkRangeAux 558 (checkCegar cert) 47 = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
