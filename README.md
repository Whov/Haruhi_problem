# S(12) ≥ 522,622,408, checked by the kernel

A Lean 4.35.0 proof that every superpermutation on 12 symbols has at least 522,622,408 letters
(`AlmanacSubmission.lower_twelve : Almanac.LowerBoundAt 12 522622408`). The previous record,
522,622,407, is [Almanac b/61](https://superpermutations.com/b/61) by Stefan Djokovic.

There is no `native_decide`: the certificate is checked by the kernel (`decide +kernel`), and the only axioms are
`propext`, `Classical.choice` and `Quot.sound`.

## What is new and what is not

Jakub Halfar's Theorem C turns an inequality about chains of pieces, with a slope c, into a bound on S(n).
Stefan Djokovic's `LowerBounds/TropicSound.lean` ([Almanac b/62](https://superpermutations.com/b/62)) proves
that inequality from a finite certificate, a collision automaton with a potential on its states. Both files are
used here unchanged. This proof uses Theorem C as it stands, and from `TropicSound.lean` the reading of a
chain as a list of seams, the walk of a word of pieces, the window flag and several lemmas about them.

One more letter at n = 12 needs a slope of 0.04428245. In the earlier format, where one step of the automaton is one
partial piece, that would take hundreds of millions of states by our estimate. Here three things make it small enough.

1. **One step is a whole gap.** The hardest chains repeat a *perfect section* (one piece of deficit 2 and then 8 full
   pieces), and once in a while a section is one or two full pieces shorter. A letter of the new automaton stands
   for g perfect sections and then a short one. The states are the nodes of a tree of 367,485 gap words, 6,841,281 in all.
   Each node has a limit: how many pieces of perfect sections can still follow before a rotation class is visited twice.
   Everything else goes back to the root, and a small check on pairs of neighbouring letters shows that such a detour
   always costs more than it can give back.
2. **Most states repeat an earlier one.** Along a word, the next letter, the limit and the score of a state are often
   those of the longest earlier state that its word ends with, so what is known there carries over. The
   words split into about 2.3 million stretches of this kind. A stretch is checked by one comparison of two long
   numbers, and only its last state needs its own check, with about 13.4 million transitions in all.
3. **Lists are packed into numbers.** A word, its potentials and its scores are numbers with 40 bits for each entry, so
   one operation on large numbers adds or compares whole lists. The kernel does these with GMP.

| file | content |
|---|---|
| `GapEval.lean`, `GapSound.lean` | parameters, gap words and standard walks |
| `GapAuto.lean` | an automaton on gaps with the right properties gives the window inequality of Theorem C, and the bound |
| `GapPack.lean`, `GapAct.lean`, `GapTree.lean` | lists packed into numbers, walks as rearrangements, look-up trees |
| `GapCert.lean`, `GapOwn.lean`, `GapPair.lean` | the checks, and the proofs that they suffice |
| `GapFast.lean` | the same checks written with the raw operations on `Nat`, about ten times faster in the kernel |
| `GapTab.lean` | tables for many words |
| `GapK12/` | the certificate, in generated files: `Data*` (words, potentials, scores), `Chk*` (stretches), `Own*` (the collision at the end of each word), `Pairs` (pairs of letters) |
| `GapK12.lean` | the bound. Slope and constant are (cn, bn, q) = (4428245, 346577960, 100000000) |

## How the certificate was found

`search/search_long.cpp` keeps the tree of gap words and, for each node, the best gain that can still follow
(policy iteration). A loop with positive gain cannot go on forever, because it must visit a rotation class twice, so
the collision in it that adds the fewest new nodes becomes a new gap word. This repeats until no positive loop is
left. The slope is raised in small steps, each starting from the words of the step before. `search/cert2.cpp` ends the search
with the letters that lose two pieces and writes the certificate, and `search/lean_files.py` and `search/lean_pairs.py`
make the Lean files from it.

    g++ -O3 -march=native -fopenmp -std=c++17 cert2.cpp -o cert2
    ./cert2 12 4428245 100000000 words.txt words_of_a_lower_slope.txt
    python3 lean_files.py words.txt.cert ../GapK12 GapK12
    python3 lean_pairs.py 12 4428245 346577960 100000000 ../GapK12 GapK12

## Build

    lake exe cache get
    lake build AlmanacSolution

On our 4-core machine the certificate takes 73 minutes to build after the libraries (about 280 minutes of processor
time). `#print axioms` lists `propext`, `Classical.choice` and `Quot.sound`. The export for the theorem is 824 MB and
takes 12 minutes. NanoDa accepts every eighth part of the certificate (1,436 of the 11,484 checks, together with all
the data) in 8 minutes with four threads; this was run before the data files were split into smaller ones, with the
same data. It has not been run on the whole export. From the smaller n = 11 certificate we expect about 4 hours with
one thread.

## Credits

The proof rests on Jakub Halfar's Theorem C and on Stefan Djokovic's `LowerBounds/TropicSound.lean`, his soundness
theorem for collision-automaton certificates (Almanac [b/62](https://superpermutations.com/b/62),
github.com/StefanDjokovic/superpermutation-almanac-lean at commit 8d7d584). The new files are the `Gap*.lean` files,
`GapK12/` and the search programs; `TropicEval.lean`, `LowerBounds/TropicNative.lean` and
`LowerBounds/TropicFast.lean` are from our earlier work at n = 13.

The project also includes Lean files by Jay Pantone, Zach Hunter, Uku Raudvere, Xiaolong Liu, Jakub Halfar and
Stefan Djokovic; `NOTICE` and `SOURCES.tsv` say which files come from where. The certificate format, the
certificate, the search programs and this text were made by Claude (Anthropic) under Bruno Bucciotti's direction.
