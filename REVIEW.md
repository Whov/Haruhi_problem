# Reviewer notes for the Superpermutation Almanac

**Author of the extension:** Bruno Bucciotti.  
**Result:** For each integer n ≥ 15, the minimum length S(n) of a
superpermutation is at least the integer `LowerPortfolio.lower n`. In Lean
the equivalent statement is quantified over all words satisfying
`Almanac.IsSuperpermutation`.

## What changes

The comparator is [Almanac #65](https://superpermutations.com/b/65), at
reviewed commit `d02b43bac4d60f4e546e176a00d728bef137ea7a`.
Its checked lower-bound function is `GeneralThree.secondBound`.
`Entry551.strict` proves that the new baseline is strictly larger
for every n ≥ 15. The merged statement takes the pointwise maximum
with additional proved branches, so it preserves this strict improvement.
`ReviewComparison.lean` records the inequality for the merged expression.

| Component | Applies at |
| --- | --- |
| `Entry551.lower` | All n ≥ 15 |
| `PortfolioPatch552.selected` | 16, 19, 22, 25 |
| `Word569.checked`, `Word559.lower20` | 17 and 20, respectively |
| `UniformReturn553.lower` | n ≡ 1 mod 3, n ≥ 19 |
| `TwoShortWord554.boundAt` | n ≡ 10 mod 21, n ≥ 31; or n ≡ 13 mod 21, n ≥ 34 |
| `Unified566.value` | n ≡ 2 mod 3, n ≥ 26 |
| `Word571.spec` with `Rates571.bound` | n ≡ 5 mod 18, n ≥ 23 |

Inapplicable branches contribute zero. For example, the included finite
certificates give at least 22,318,554,325,075 at n=16,
377,929,702,571,000 at n=17, and 2,560,989,430,180,566,447 at n=20.
These are lower bounds, not exact minima. There is no claim for n≤14,
no new asymptotic coefficient, and no points expected under the
[current rules](https://superpermutations.com/docs/points).

The additional work formalizes obstructions to long strings of cheap
transitions: a collision repeats a permutation already covered. The
proofs account for the resulting more expensive transitions and transfer
that accounting to unrestricted superpermutations. See [NOTICE](NOTICE)
and the component notices in `provenance/` for code origins, attribution,
and the disclosure of ChatGPT assistance.

## Submission checklist

After the local build and axiom audit, commit the archive contents at
the root of a public, non-fork GitHub repository under Bruno's account,
without build outputs. On the [submission form](https://superpermutations.com/lean/submit),
use the exact commit SHA. Check that the preview shows exactly one custom
statement with the theorem name above, and that the interpreted scope is
n ≥ 15. Set Bruno Bucciotti as author and preserve the credits in the
repository. The site then runs its hosted Lean and NanoDa checks and
reviews the interpretation. Keep the branch until the submission is
archived. See the [Almanac Lean guide](https://superpermutations.com/lean.txt).
