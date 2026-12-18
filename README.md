# Consolidated general lower bound for superpermutations

Bruno Bucciotti. See [NOTICE](NOTICE) for prior mathematics and code credits,
including Jay Pantone and Jaehun Jung, and for the AI-assistance disclosure.
Upstream notices and licenses are preserved.

For every integer **n ≥ 15**, every superpermutation on n symbols has length
at least `LowerPortfolio.lower n`. The bound is a maximum of proved lower
bounds, including residue classes and special sizes. It uses the official
`Almanac.Word` and `Almanac.IsSuperpermutation` definitions.

- Result: `AlmanacSubmission.strongest_lower_portfolio` in `AlmanacSolution.lean`.
- Submission format: one custom statement. Modulo conditions and the maximum
  do not fit the Almanac's formula template.
- Status: Local direct Lean verification passed. See [VERIFICATION.md](VERIFICATION.md) for the audit and remaining independent checks.
- See [REVIEW.md](REVIEW.md) for the mathematical interpretation, comparison
  against the preceding bound, and the submission checklist.

Local replay with Lean 4.35.0 and Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`:

```sh
lake build AlmanacSolution
lake env lean AuditPortfolio.lean
lake build ReviewComparison
```

The last command independently proves the comparison with the earlier bound
inside Lean. Neither audit is listed as a submission result.
