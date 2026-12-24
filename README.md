# S(13) ≥ 6,746,627,286

A Lean 4.35.0 proof that every superpermutation on 13 symbols has at least 6,746,627,286 letters
(`AlmanacSubmission.lower_thirteen : Almanac.LowerBoundAt 13 6746627286`). The previous record,
6,746,627,284, is Stefan Djokovic's ([Almanac b/62](https://superpermutations.com/b/62)).
The proof uses `decide +kernel` only: its axioms are `propext`, `Classical.choice` and `Quot.sound`.

## What is new and what is not

The proof framework is not new. Jakub Halfar's Theorem C turns an inequality about chains of pieces, with a
slope c, into a bound on S(n). Stefan Djokovic's `LowerBounds/TropicSound.lean` proves that inequality
from a finite certificate: a set of forbidden words (each makes the chain visit a rotation class twice), the
Aho–Corasick automaton of these words, and a potential on its states. Both are used here unchanged.

New here is the certificate for n = 13 in `LowerBounds/TropicS13/`:

| | b/62 | here |
|---|---:|---:|
| slope c | 40/243 = 0.164609… | 94/571 = 0.164623… |
| (cn, bn, q) | (40, 1696, 243) | (94, 4086, 571) |
| automaton states | 27,868 | 39,353 |
| forbidden words | 458 | 972 |
| bound | 6,746,627,284 | 6,746,627,286 |

`LowerBounds/TropicFast.lean` is also new. The longest forbidden word has 2,076 macro-letters (about 20,000
pieces). The witness check in `TropicSound.lean` walks a word piece by piece and leaves every entry code
unevaluated until the end, and NanoDa overflows an 8 MB stack on that. `TropicFast.lean` has a check that evaluates
each code at once and halves the word at each level, with a proof that it implies the original check.

## How the certificate was found

`search/` has the programs and the 570 generating patterns.

1. `search.cpp` looks for a cycle of positive weight in the automaton. Repeating such a cycle must revisit a
   rotation class, so the shortest collisions in it, and their reversals, are added as forbidden words.
   This repeats until no positive cycle is left. The slope is raised in small steps, and each step starts from
   the previous potentials; without that, the search does not converge close to the limit.
2. `prune.cpp` removes forbidden words while the certificate stays valid (77,978 states became 39,443).
3. `dump.cpp` writes the automaton and its potentials. `export.py` rebuilds everything else from the words with
   separate code, checks every condition of `CertValid` in exact integers, and writes the Lean files.

## Build

    lake exe cache get
    lake build AlmanacSolution

The certificate is split into small files, so that each Lean process needs little memory.

Checked on 23 December 2026: `lake build AlmanacSolution` succeeds. On its export, `lake comparator` (statement,
axioms and Lean's kernel, without its sandbox) accepts `lower_thirteen` in 14 minutes, and NanoDa accepts all
15,427 declarations in 25 minutes, with one thread and an 8 MB stack.

## Credits

The proof rests on Stefan Djokovic's `LowerBounds/TropicSound.lean`, his soundness theorem for collision-automaton
certificates (Almanac [b/62](https://superpermutations.com/b/62),
github.com/StefanDjokovic/superpermutation-almanac-lean at commit 8d7d584), and on Jakub Halfar's Theorem C. Only
the certificate for n = 13, `LowerBounds/TropicFast.lean` and the search programs are new.

The project also includes Lean files by Jay Pantone, Zach Hunter, Uku Raudvere, Xiaolong Liu, Jakub Halfar and
Stefan Djokovic; `NOTICE` and `SOURCES.tsv` say which files come from where. The certificate, the search programs and this text were made by Claude (Anthropic) under
Bruno Bucciotti's direction.
