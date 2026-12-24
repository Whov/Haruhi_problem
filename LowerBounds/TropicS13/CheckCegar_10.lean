import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_cegar_10 : checkRangeAux 778 (checkCegar cert) 106 = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
