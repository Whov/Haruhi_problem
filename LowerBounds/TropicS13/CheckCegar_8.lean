import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_cegar_8 : checkRangeAux 605 (checkCegar cert) 77 = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
