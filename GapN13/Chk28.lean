import GapN13.Dat

/-! Generated. The stretches of the words, as numbers (see `dec`). -/

namespace SuperpermLowerBounds.Tropic.GapA.GapN13

theorem w224 : ∀ i, 3584 ≤ i → i < 3587 → ∃ l, wordB params dat i l = true :=
  wordsF_spec (p := params) (by decide) 1189 3587 (ls := [
    0xdb88c090003ec867d000320bf1a0002a6fdfb0001a9d8850000c5237d000184cf6f0001b7d57d0000c5237d000001d9c1000000000a,
    0x492ba790001a9d8850000c5237d0000000003,
    0x2d52f2d00049744200003162207000252ca5c00018f80a00000cc60b100008b7bd200032472960002596e450001950ddd000000000a]) (by decide +kernel)

end SuperpermLowerBounds.Tropic.GapA.GapN13
