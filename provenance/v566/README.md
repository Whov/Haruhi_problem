# Successor-aware lower bound for alphabet sizes 2 modulo 3

Author of the extension: Bruno Bucciotti.

The custom statement in `AlmanacSolution.lean` concerns N = 3g + 2
for every g >= 8. It uses the unrestricted Almanac coverage predicate.
For even g it uses the v565 tariff g+3. For odd g, it replaces the v544
tariff 2g+1 by 2g, using the same successor-aware counting argument
as v565 and the existing geometric collision witnesses.

`Unified566.strict` compares the new function with both relevant v551
component formulas on the entire range. This comparison is not a claim
to beat every subsequent specialized bound. In particular, the v563
bound at N=41 remains stronger. The first two new odd-branch values
are in `OddHead566.at29` and `OddHead566.at35`.

This package is private. A local Lean kernel check is separate from
Almanac's hosted Lean and NanoDa checks, custom-statement review, and
eligibility rules. Nothing has been submitted. See NOTICE for credits.
