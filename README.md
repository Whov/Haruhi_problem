# A stronger general lower bound for superpermutations

**Bruno Bucciotti**, author of the extension. This is a private candidate
for Almanac submission. It has not been submitted or reviewed by the site.

`AlmanacSubmission.improved_general_lower` is a custom statement for every
alphabet size n ≥ 13. It uses the official `Almanac.Word` and
`Almanac.IsSuperpermutation` definitions. The most recent strengthening
is in the n ≡ 2 (mod 3) branch, in `source/TwoSided*.lean`. The other
branches are in `DirectedPacking` and `PaidBranchEntry`. The
[reviewer's note](paper/main.pdf) describes the theorem and the range
in which the strengthened branch improves the published general bound.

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
  Uku Raudvere, Xiaolong Liu, and Jay Pantone**. Their source-level
  credits and licenses are retained in `licenses/`. See `NOTICE` and
  the exact module inventory in `verification/source-provenance.tsv`.
- The extension proves new collision exclusions and uses them to
  strengthen the count of costly transitions. OpenAI's ChatGPT assistant
  developed the new arguments, Lean formalization and draft write-up
  under Bruno Bucciotti's direction.

## Verification and submission

Run `lake build AlmanacSolution` using the pinned Lean 4.35.0 toolchain
and Mathlib commit. Then run `lake env lean verification/Audit.lean`.
The original stronger theorem passed a direct local Lean kernel check;
`verification/prior-direct-axioms.log` records that prior check.
See `verification/status.md` for the check of this package. The local
check does not replace the Almanac's Lean and NanoDa checks.

Follow the [Almanac's submission guide](https://superpermutations.com/lean.txt):
submit a commit in a public repository under the author's own GitHub
account. This statement requires manual interpretation. In the form,
list Bruno Bucciotti for the extension and keep the upstream credit in
the included write-up and source notices.
