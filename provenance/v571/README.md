# An alternating-gap improvement for superpermutation lower bounds

Bruno Bucciotti, author of the extension.

The named statement in `AlmanacSolution.lean` holds for every alphabet size
of the form `18*h+5` with `1≤h`. It uses the official word and
superpermutation definitions. The displayed progression is a custom statement,
not a fixed-size points claim. The Lean proof rules out long alternating
runs inside the aligned light segments, accounts for costly separators, and
then uses the whole-word transfer. `Word571.lean` also gives values at 23 and
41. `Audit571.lean` is separate from the submission entry.

This extends Bucciotti's #65 and earlier progression result. It relies on Jay
Pantone's chain-return formalization (#34), Jaehun Jung's alternating-chain
results and Lean formalization (#52/#55), and reused formalization contributions
by Zach Hunter, Uku Raudvere, Xiaolong Liu and Jakub Halfar. See NOTICE and LICENSE.
The new ingredients are the alternating short/long period exclusion, saturation
argument, and corresponding stronger accounting. OpenAI ChatGPT assisted with
proof development and formalization under Bruno Bucciotti's direction.

The source uses Lean 4.35.0 and the Mathlib revision in the archive's Lake
configuration. No built objects are included. A local test is not the same as
Almanac-hosted Lean/NanoDa verification or review.
