import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_over_35 : checkRangeChunked 35840 1024 (checkOverridesState cert) = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
