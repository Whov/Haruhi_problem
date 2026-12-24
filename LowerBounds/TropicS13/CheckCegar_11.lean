import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_cegar_11 : checkRangeAux 884 (checkCegar cert) 88 = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
