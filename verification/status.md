# Verification status

- A clean `lake build AlmanacSolution` with Lean 4.35.0 and the pinned Mathlib
  commit completes. `lake env lean verification/Audit.lean` lists only
  `propext`, `Classical.choice` and `Quot.sound`.
- The export of `RepeatPacking.checked_repeat` (the new branch, n divisible
  by 3) is accepted by NanoDa 0.4.19 with a stack of 8 MB.
- The export of `AlmanacSubmission.stronger_general_lower` needs a larger
  stack in NanoDa: with 8 MB it overflows, and so does the export of
  `GeneralThree.checked_second_lower`, the theorem of Almanac #65, by itself.
  With a stack of 64 MB NanoDa accepts `stronger_general_lower` in 130 s.
- The 156 inherited source modules are unchanged; see `source-provenance.tsv`.
- No hosted verdict or manual statement approval has been obtained.
