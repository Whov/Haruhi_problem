# Namespace separation in the consolidated proof

When separately checked components were imported into one module, Lean
detected declarations with identical names in the independently vendored
559, 560 and 569 proof branches. The merged archive puts the helper-copy
namespaces in separate scopes and updates their references. The mathematical
statements, lower-bound expressions, witnesses and proofs are otherwise
unchanged. The one submitted theorem remains
`AlmanacSubmission.strongest_lower_portfolio`.

Changed modules: ```LedgerCore569.lean, LedgerHelpers560.lean, Lift563.lean, Lift571.lean, LiteralCore569.lean, LiteralHelpers560.lean, LowerPortfolio.lean, Rates563.lean, Rates571.lean, Whole571.lean, Word569.lean```.

The original credit and licenses are in NOTICE, licenses/ and provenance/.
The regenerated source manifest corresponds to this archive, not the earlier
unverified checkpoint.
