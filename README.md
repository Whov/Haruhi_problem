# S(11) ≥ 43,917,906, checked by the kernel

A Lean 4.35.0 proof that every superpermutation on 11 symbols has at least 43,917,906 letters
(`AlmanacSubmission.lower_eleven : Almanac.LowerBoundAt 11 43917906`). Jakub Halfar proved this bound first
([Almanac b/64](https://superpermutations.com/b/64)), with a search of 2,280,345,812 states that runs as compiled code
(`native_decide`). This is a new proof of the same bound without `native_decide`: a certificate that the kernel checks
(`decide +kernel`). The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## What is new and what is not

Jakub Halfar's Theorem C turns an inequality about chains of pieces, with a slope c, into a bound on S(n).
Stefan Djokovic's `LowerBounds/TropicSound.lean` ([Almanac b/62](https://superpermutations.com/b/62)) proves
that inequality from a finite certificate, a collision automaton with a potential on its states. Both files are
used here unchanged. This proof uses Theorem C as it stands, and from `TropicSound.lean` the reading of a
chain as a list of seams, the walk of a word of pieces, the window flag and several lemmas about them.

The bound needs a slope of about 0.09334, where Halfar found no certificate in the earlier format, whose steps are single
partial pieces. Here three things make a certificate small enough for the kernel.

1. **One step is a whole gap.** The hardest chains repeat a *perfect section* (one piece of deficit 2 and then 7 full
   pieces), and once in a while a section is one or two full pieces shorter. A letter of the new automaton stands
   for g perfect sections and then a short one. The states are the nodes of a tree of 39,667 gap words, 605,494 in all.
   Each node has a limit: how many pieces of perfect sections can still follow before a rotation class is visited twice.
   Everything else goes back to the root, and a small check on pairs of neighbouring letters shows that such a detour
   always costs more than it can give back.
2. **Most states repeat an earlier one.** Along a word, the next letter, the limit and the score of a state are often
   those of the longest earlier state that its word ends with, so what is known there carries over. The
   words split into about 220,000 stretches of this kind. A stretch is checked by one comparison of two long
   numbers, and only its last state needs its own check, with about 1.5 million transitions in all.
3. **Lists are packed into numbers.** A word, its potentials and its scores are numbers with 40 bits for each entry, so
   one operation on large numbers adds or compares whole lists. The kernel does these with GMP.

| file | content |
|---|---|
| `GapEval.lean`, `GapSound.lean` | parameters, gap words and standard walks |
| `GapAuto.lean` | an automaton on gaps with the right properties gives the window inequality of Theorem C, and the bound |
| `GapPack.lean`, `GapAct.lean`, `GapTree.lean` | lists packed into numbers, walks as rearrangements, look-up trees |
| `GapCert.lean`, `GapOwn.lean`, `GapPair.lean` | the checks, and the proofs that they suffice |
| `GapFast.lean` | the same checks written with the raw operations on `Nat`, about ten times faster in the kernel |
| `GapTab.lean`, `GapTab2.lean` | tables for many words |
| `GapK11/` | the certificate, in generated files: `Data*` (words, potentials, scores), `Chk*` (stretches), `Own*` (the collision at the end of each word), `Pairs` (pairs of letters) |
| `GapK11.lean` | the bound. Slope and constant are (cn, bn, q) = (933400, 54624800, 10000000) |

## How the certificate was found

`search/search_long.cpp` keeps the tree of gap words and, for each node, the best gain that can still follow
(policy iteration). A loop with positive gain cannot go on forever, because it must visit a rotation class twice, so
the collision in it that adds the fewest new nodes becomes a new gap word. This repeats until no positive loop is
left. The slope is raised in small steps, each starting from the words of the step before. `search/cert2.cpp` ends the search
with the letters that lose two pieces and writes the certificate, and `search/lean_files.py` and `search/lean_pairs.py`
make the Lean files from it.

    g++ -O3 -march=native -fopenmp -std=c++17 cert2.cpp -o cert2
    ./cert2 11 933400 10000000 words.txt words_of_a_lower_slope.txt
    python3 lean_files.py words.txt.cert ../GapK11 GapK11
    python3 lean_pairs.py 11 933400 54624800 10000000 ../GapK11 GapK11

## Build

    lake exe cache get
    lake build AlmanacSolution

On our 4-core machine the certificate takes about 20 minutes to build after the libraries, next to another job.
`#print axioms` lists `propext`, `Classical.choice` and `Quot.sound`. The export for the theorem is 181 MB, and NanoDa
accepts it in 24 minutes with one thread.

## Credits

The proof rests on Jakub Halfar's Theorem C and on Stefan Djokovic's `LowerBounds/TropicSound.lean`, his soundness
theorem for collision-automaton certificates (Almanac [b/62](https://superpermutations.com/b/62),
github.com/StefanDjokovic/superpermutation-almanac-lean at commit 8d7d584). The new files are the `Gap*.lean` files,
`GapK11/` and the search programs; `TropicEval.lean`, `LowerBounds/TropicNative.lean` and
`LowerBounds/TropicFast.lean` are from our earlier work at n = 13.

The project also includes Lean files by Jay Pantone, Zach Hunter, Uku Raudvere, Xiaolong Liu, Jakub Halfar and
Stefan Djokovic; `NOTICE` and `SOURCES.tsv` say which files come from where. The certificate format, the
certificate, the search programs and this text were made by Claude (Anthropic) under Bruno Bucciotti's direction.
