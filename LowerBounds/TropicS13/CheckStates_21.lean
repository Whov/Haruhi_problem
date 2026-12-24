import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_states_21 : checkRangeChunked 21504 1024 (stateCheck cert) = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
