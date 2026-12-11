# Verification status

- The stronger theorem was checked locally before packaging; see
  `prior-direct-axioms.log` for the exact axiom inventory.
- The packaged files have the four current Almanac library declarations,
  the scaffold's definitions and toolchain, a pinned Mathlib manifest, and
  a single custom theorem whose proof is a named result. All nine checked-out
  dependencies matched the pinned commits and the upstream Mathlib manifest.
- The 156 inherited source modules were checked byte-for-byte against the
  cited Jung commit and its module inventory. All upstream license texts and
  notices were retained.
- Run `lake build AlmanacSolution`, then
  `lake env lean verification/Audit.lean` to certify a fresh local build
  of this ZIP. This packaging check does not certify that the build
  completed. No hosted Lean/NanoDa verdict or manual statement approval
  has been obtained.
