# S(13) ≥ 6,746,627,287, checked by the kernel

A Lean 4.35.0 proof that every superpermutation on 13 symbols has at least 6,746,627,287 letters
(`AlmanacSubmission.lower_thirteen : Almanac.LowerBoundAt 13 6746627287`). The previous record,
6,746,627,286, is [Almanac b/69](https://superpermutations.com/b/69).

There is no `native_decide`: the certificate is checked by the kernel (`decide +kernel`), and the only axioms are
`propext`, `Classical.choice` and `Quot.sound`.

## What is new and what is not

Jakub Halfar's Theorem C turns an inequality about chains of pieces, with a slope c, into a bound on S(n).
Stefan Djokovic's `LowerBounds/TropicSound.lean` ([Almanac b/62](https://superpermutations.com/b/62)) proves
that inequality from a finite certificate, a collision automaton with a potential on its states. Both files are
used here unchanged. This proof uses Theorem C as it stands, and from `TropicSound.lean` the reading of a
chain as a list of seams, the walk of a word of pieces, the window flag and several lemmas about them.

One more letter at n = 13 needs a slope of about 0.164637. In the earlier format, where one step of the automaton is one
partial piece, that takes 14.2 million states, too many for the kernel. Here three things make it small.

1. **One step is a whole gap.** The hardest chains repeat a *perfect section* (one piece of deficit 2 and then 9 full
   pieces), and once in a while a section is one or two full pieces shorter. A letter of the new automaton stands
   for g perfect sections and then a short one. The states are the nodes of a tree of 3,587 gap words, 1,114,850 in all.
   Each node has a limit: how many pieces of perfect sections can still follow before a rotation class is visited twice.
   Everything else goes back to the root, and a small check on pairs of neighbouring letters shows that such a detour
   always costs more than it can give back.
2. **Most states repeat an earlier one.** Along a word, the next letter, the limit and the score of a state are nearly
   always those of the longest earlier state that its word ends with, so what is known there carries over. The
   words split into about 45,000 stretches of this kind. A stretch is checked by one comparison of two long
   numbers, and only its last state needs its own check, with about 150,000 transitions in all.
3. **Lists are packed into numbers.** A word, its potentials and its scores are numbers with 40 bits for each entry, so
   one operation on large numbers adds or compares whole lists. The kernel does these with GMP.

| file | content |
|---|---|
| `GapEval.lean`, `GapSound.lean` | parameters, gap words and standard walks |
| `GapAuto.lean` | an automaton on gaps with the right properties gives the window inequality of Theorem C, and the bound |
| `GapPack.lean`, `GapAct.lean`, `GapTree.lean` | lists packed into numbers, walks as rearrangements, look-up trees |
| `GapCert.lean`, `GapOwn.lean`, `GapPair.lean` | the checks, and the proofs that they suffice |
| `GapFast.lean` | the same checks written with the raw operations on `Nat`, about ten times faster in the kernel |
| `GapN13/` | the certificate, in generated files: `Data*` (words, potentials, scores), `Chk*` (stretches), `Own*` (the collision at the end of each word), `Pairs` (pairs of letters) |
| `GapN13.lean` | the bound. Slope and constant are (cn, bn, q) = (1646372, 47344112, 10000000) |

## How the certificate was found

`search/search_long.cpp` keeps the tree of gap words and, for each node, the best gain that can still follow
(policy iteration). A loop with positive gain cannot go on forever, because it must visit a rotation class twice, so
the collision in it that adds the fewest new nodes becomes a new gap word. This repeats until no positive loop is
left. The slope is raised in small steps, each starting from the words of the step before. `search/cert2.cpp` ends the search
with the letters that lose two pieces and writes the certificate, and `search/lean_files.py` and `search/lean_pairs.py`
make the Lean files from it.

    g++ -O3 -march=native -fopenmp -std=c++17 cert2.cpp -o cert2
    ./cert2 13 1646372 10000000 words.txt words_of_a_lower_slope.txt
    python3 lean_files.py words.txt.cert ../GapN13 GapN13
    python3 lean_pairs.py 13 1646372 47344112 10000000 ../GapN13 GapN13

## Build

    lake exe cache get
    lake build AlmanacSolution

On our 4-core machine a clean build takes 21 minutes after Mathlib's files are fetched, of which the certificate takes about 7
(12 minutes of CPU time, up to 7.5 GB for each Lean process, most of it Mathlib's files mapped into memory).
`#print axioms` lists `propext`, `Classical.choice` and `Quot.sound`. The export for the theorem is 158 MB, and NanoDa
accepts it in 9.5 minutes with one thread.

## Credits

The proof rests on Jakub Halfar's Theorem C and on Stefan Djokovic's `LowerBounds/TropicSound.lean`, his soundness
theorem for collision-automaton certificates (Almanac [b/62](https://superpermutations.com/b/62),
github.com/StefanDjokovic/superpermutation-almanac-lean at commit 8d7d584). The new files are the `Gap*.lean` files,
`GapN13/` and the search programs; `TropicEval.lean`, `LowerBounds/TropicNative.lean` and
`LowerBounds/TropicFast.lean` are from our earlier work at n = 13.

The project also includes Lean files by Jay Pantone, Zach Hunter, Uku Raudvere, Xiaolong Liu, Jakub Halfar and
Stefan Djokovic; `NOTICE` and `SOURCES.tsv` say which files come from where. The certificate format, the
certificate, the search programs and this text were made by Claude (Anthropic) under Bruno Bucciotti's direction.
