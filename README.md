# S(13) ≥ 6,746,627,287

A Lean 4.35.0 proof that every superpermutation on 13 symbols has at least 6,746,627,287 letters
(`AlmanacSubmission.lower_thirteen : Almanac.LowerBoundAt 13 6746627287`). The previous record,
6,746,627,286, is [Almanac b/69](https://superpermutations.com/b/69), checked by the kernel.

This proof uses `native_decide` once, in `TropicN13.lean`: compiled code rebuilds a certificate with
about 14.2 million states and checks it. All other steps are checked by the kernel.

## What is new and what is not

The proof framework is not new. Jakub Halfar's Theorem C turns an inequality about chains of pieces, with a
slope c, into a bound on S(n). Stefan Djokovic's `LowerBounds/TropicSound.lean`
([Almanac b/62](https://superpermutations.com/b/62)) proves that inequality from a finite certificate: a set of
forbidden words (each makes the chain visit a rotation class twice), the Aho–Corasick automaton of these words,
and a potential on its states. Both are used here unchanged.

A higher slope gives a better bound, but the number of states grows quickly near the limit:

| | b/62 | b/69 | here |
|---|---:|---:|---:|
| slope c | 0.164609… | 0.164623… | 0.1646375 |
| automaton states | 27,868 | 39,353 | about 14.2 million |
| bound | 6,746,627,284 | 6,746,627,286 | 6,746,627,287 |

A certificate of this size does not fit in Lean source files and is too large for the kernel. New here:

- `TropicEval.lean` imports only Lean's core. `build` makes the whole certificate (trie, failure links,
  transitions, potentials) from its forbidden words, and `checkAll` tests every condition that a valid
  certificate must satisfy. Nothing is assumed about `build`: if it were wrong, `checkAll` would return `false`.
- `LowerBounds/TropicNative.lean` proves, in the kernel, that `checkAll p D = true` gives Djokovic's
  `CertValid`, and so the bound (`covers_length_ge_of_checkAll`).
- `TropicN13Words.lean` has the forbidden words as compressed text (1.1 MB).
- `TropicN13.lean` runs the check with `native_decide` and states the bound. The slope and constant are
  (cn, bn, q) = (16463750, 665987500, 100000000).

`TropicEval` is built with `precompileModules = true`, so the check runs as native code and not in the
interpreter. It uses no `partial`, `unsafe`, `extern` or `implemented_by`.

## How the certificate was found

`search/` has the programs.

1. `search.cpp` looks for a cycle of positive weight in the automaton. Repeating such a cycle must revisit a
   rotation class, so the shortest collisions in it, and their reversals, are added as forbidden words.
   This repeats until no positive cycle is left. The slope is raised in small steps from an earlier certificate.
2. `export.cpp` keeps the words that the certificate uses and finds the two colliding blocks of each.
   `compress.py` and `lean_files.py` write the Lean files.

The commands of the last step, where `words.txt` is the file of forbidden words that the search keeps:

    Q=100000000 ./search 13 3 0.1646375 0 0.1646375 36000 words.txt
    LOOSE=3 Q=100000000 ./export 13 3 0.1646375 0 0.1646375 3600 words.txt
    python3 compress.py words.txt.bin text.txt
    python3 lean_files.py text.txt . 13 16463750 665987500 100000000 3 TropicN13

## Build

    lake exe cache get
    lake build AlmanacSolution

Checked on 25 December 2026: `lake build AlmanacSolution` succeeds. `TropicN13.lean`, with the compiled check, takes
5 minutes on one core and about 9.5 GB of memory. On the export of `lower_thirteen`, `lake comparator` (Lean's kernel,
without its sandbox) and NanoDa (13,568 declarations, one thread, 8 MB stack) accept everything else in under a minute
each. The axioms are `propext`, `Classical.choice`, `Quot.sound` and the one that `native_decide` adds,
`TropicN13.run_eq._native.native_decide.ax_1_1`.

## Credits

The proof rests on Stefan Djokovic's `LowerBounds/TropicSound.lean`, his soundness theorem for collision-automaton
certificates (Almanac [b/62](https://superpermutations.com/b/62),
github.com/StefanDjokovic/superpermutation-almanac-lean at commit 8d7d584), and on Jakub Halfar's Theorem C. Only
the files named above, `LowerBounds/TropicFast.lean` (from b/69) and the search programs are new.

The project also includes Lean files by Jay Pantone, Zach Hunter, Uku Raudvere, Xiaolong Liu, Jakub Halfar and
Stefan Djokovic; `NOTICE` and `SOURCES.tsv` say which files come from where. The certificate, the search programs
and this text were made by Claude (Anthropic) under Bruno Bucciotti's direction.
