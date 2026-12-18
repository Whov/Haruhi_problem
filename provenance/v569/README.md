# Lower bound at 17 symbols, v569

Author of the extension: Bruno Bucciotti. Statement:
Almanac.LowerBoundAt 17 377929702571000. Entry point:
AlmanacSubmission.lower_residue_one_17 in AlmanacSolution.lean.

Lean kernel replay verified the full theorem. This is not an Almanac-hosted
check or NanoDa run. No submission was made.

The framework and inherited Lean code build on Jaehun Jung’s Almanac
[#52](https://superpermutations.com/b/52) (e2816d6f0ea7ef410bcc72688f8c5f2f606ca33f)
and [#55](https://superpermutations.com/b/55), and Jay Pantone’s
[#34](https://superpermutations.com/b/34). Inherited code and licenses
are preserved. New ingredients: two occupied-coordinate collisions,
a compact verified chart evaluation and a finite suffix-price certificate.
OpenAI ChatGPT assisted with proof ideas, formalization, computation and
writing under Bruno Bucciotti’s direction. See NOTICE for additional credits.

Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
Lake target: AlmanacSolution. Files in reproduce/ generate the finite
certificates from input data; they are not used by Lean. The hosted Almanac eligibility rules are separate;
this finite n=17 result is outside the current points range.
