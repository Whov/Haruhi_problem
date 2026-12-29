# A stronger general lower bound for superpermutations

**Bruno Bucciotti**, author of the extension.

`AlmanacSubmission.stronger_general_lower` is a custom statement for every
alphabet size n ≥ 13. It uses the official `Almanac.Word` and
`Almanac.IsSuperpermutation` definitions. It strengthens
[Almanac #65](https://superpermutations.com/b/65) at every n ≥ 15 divisible
by 3 and equals it at every other n; `GeneralThree.third_gt_second` proves
the strict improvement. The new argument is in `source/RepeatScore.lean`,
`source/RepeatPacking.lean` and `source/RepeatEntry.lean`, and
`source/RepeatValues.lean` evaluates it: 1,401,154,860,965 at n = 15
(49 more than #65), 6,779,149,503,715,131 at n = 18 and
53,646,169,306,336,625,348 at n = 21. The [reviewer's note](paper/main.tex)
describes the theorem.

## Priority and reuse

- **Jaehun Jung** established the [alternating-chain general lower bound
  (Almanac #55)](https://superpermutations.com/b/55) and its Lean
  formalization. This project reuses portions of that source at
  [commit 29b4ac6](https://github.com/aistaralchemist-cyber/superpermutation-bounds-2026/tree/29b4ac619862ccf9c5a15dacfbb8ed80ba6a25b2).
  His [earlier fourteen-symbol work (#52)](https://superpermutations.com/b/52)
  is a source for the slot-coordinate method, and its specialized lower
  bound at n = 14 is still stronger than the bound here.
- **Jay Pantone** established the [chain-return general lower bound
  (#34)](https://superpermutations.com/b/34) and the chain-to-word
  transfer used here, at [commit ad72ab5](https://github.com/jaypantone/2026-10-superpermutation-lower-palomar/tree/ad72ab5010e945b5c8768a918281778c834dcc40).
- The inherited development also credits **Jakub Halfar, Zach Hunter,
  Uku Raudvere, Xiaolong Liu, and Jay Pantone**. See `NOTICE`
  and the exact module inventory in `verification/source-provenance.tsv`.
- The earlier extension (#65) proves new collision exclusions and uses
  them to strengthen the count of costly transitions. OpenAI's ChatGPT
  assistant developed those arguments under Bruno Bucciotti's direction.
- The new step for n divisible by 3 uses Pantone's return theorem for a
  repeated pair of chains (`actual_periodic_pair_avoidance`). Anthropic's
  Claude developed the argument, its Lean formalization and the draft
  write-up under Bruno Bucciotti's direction.

## Verification and submission

Run `lake build AlmanacSolution` using the pinned Lean 4.35.0 toolchain
and Mathlib commit. Then run `lake env lean verification/Audit.lean`.
See `verification/status.md`. The statement needs manual interpretation.
