import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_over_5 : checkRangeChunked 5120 1024 (checkOverridesState cert) = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
