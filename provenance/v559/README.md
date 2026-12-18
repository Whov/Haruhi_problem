# Mixed-run lower bounds, v559

Author of the extension: Bruno Bucciotti.

This private archive contains two locally kernel-checked bounds for actual words. It is not an Almanac acceptance or hosted check. The finite sizes are outside the current points range. Local direct kernel replay is separate from a fresh Lake or NanoDa build.

The generic position bridge uses the v554 slot detector and the v558 model
certificates. Boundary factor extraction is adapted from Jaehun Jung’s
Almanac #52, Git commit e2816d6f0ea7ef410bcc72688f8c5f2f606ca33f.
See NOTICE for the inherited proof and the credit to Jay Pantone and
collaborators. OpenAI ChatGPT assisted with proof ideas, formalization,
computation, and writing under Bruno Bucciotti’s direction.

Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The Lake target is `AlmanacSolution`. No native_decide or placeholders are used in
the checked proof modules. The checked modules list their axiom inventory.
Nothing was sent to the Almanac.
