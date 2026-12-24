import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_states_30 : checkRangeChunked 30720 1024 (stateCheck cert) = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
