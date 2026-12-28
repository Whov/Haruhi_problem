import GapN13.Dat

/-! Generated. The collisions at the ends of the words. -/

namespace SuperpermLowerBounds.Tropic.GapA.GapN13

theorem o112 : ∀ i, 3584 ≤ i → i < 3587 →
    LimOk 13 (dat.word i (dat.len i)) (dat.lim i (dat.len i)) :=
  ownsB_spec (by norm_num) (by norm_num) tabs (ls := [⟨9,4,0⟩,⟨3,8,0⟩,⟨1,8,0⟩]) (by decide +kernel)

end SuperpermLowerBounds.Tropic.GapA.GapN13
