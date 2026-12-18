# Local verification

- Input source archive SHA-256: 7ad6151a96935c0c3171c25676557730871953c4e50bff15ec95974ff40ad674.
- The exact submitted theorem source and its project dependency closure passed
  direct Lean 4.35.0 checking using the pinned Mathlib revision
  56a005855ea17e0b0958f73ec801ae140b0a1679. No trust in an unchecked stub or new
  axiom was required. All project modules in this closure were rebuilt.
- Lean's axiom audit:

```text
'AlmanacSubmission.strongest_lower_portfolio' depends on axioms: [propext, Classical.choice, Quot.sound]
'lower_portfolio_strict_over_almanac65' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This is a local direct replay. A fresh `lake build AlmanacSolution` and the
Almanac hosted Lean/NanoDa checks and custom statement review are distinct.
No GitHub changes or Almanac submission were made.
