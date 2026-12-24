import LowerBounds.TropicS13.Data

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds.Tropic

theorem chk_states_31 : checkRangeChunked 31744 1024 (stateCheck cert) = true := by decide +kernel

end SuperpermLowerBounds.Tropic.TropicS13
