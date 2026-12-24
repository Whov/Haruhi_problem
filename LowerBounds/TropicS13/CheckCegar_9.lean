import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_cegar_9 : checkRangeAux 682 (checkCegar cert) 96 = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
