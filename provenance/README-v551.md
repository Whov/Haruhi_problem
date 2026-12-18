# General superpermutation lower bound from n = 15

The custom Almanac claim gives one lower-bound function for every integer
n ≥ 15. Its three generic branches combine the latest covering-word proofs;
from n ≥ 26 the older uniform function is retained as an additional proved
fallback. At n = 15 and n = 16 it uses separately proved finite estimates.
`Entry551.strict` proves a strict increase over the archived Almanac #65
function at every n ≥ 15. At n = 16, the local six-piece successor exclusion
gives 22,318,554,324,981 (+148 over #65). This does not claim any improvement
in the fixed-size points range (n ≤ 14) or any new upper bound or word.

Target: `lake build AlmanacSolution` with Lean 4.35.0 and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Only direct local Lean
source verification and an axiom audit are claimed, not a fresh Lake build,
hosted Lean, NanoDa, manual review, or submission. See NOTICE and licenses/.
