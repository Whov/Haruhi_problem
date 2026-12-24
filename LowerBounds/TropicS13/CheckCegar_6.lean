import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_cegar_6 : checkRangeAux 510 (checkCegar cert) 48 = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
