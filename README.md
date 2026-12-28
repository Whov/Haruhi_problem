# S(11) ≥ 43,917,907

A Lean 4.35.0 proof that every superpermutation on 11 symbols has at least 43,917,907 letters
(`AlmanacSubmission.lower_eleven : Almanac.LowerBoundAt 11 43917907`). The previous record,
43,917,906, is [Almanac b/64](https://superpermutations.com/b/64) by Jakub Halfar.

This proof uses `native_decide` once, in `LazyN11.lean`: compiled code goes through a search tree of about 93 billion
pieces. All other steps are checked by the kernel.

## What is new and what is not

Jakub Halfar's Theorem C turns an inequality about chains of pieces, with a slope c and a constant b, into a bound on
S(n). It is used here as it stands. From Stefan Djokovic's `LowerBounds/TropicSound.lean`
([Almanac b/62](https://superpermutations.com/b/62)), also unchanged, come the reading of a chain as a list of seams,
the walk of a word of pieces, the window flag and several lemmas about them.

For 43,917,907 Theorem C needs c = 0.09418 with b at most 7.87. The hardest chains are very regular: they repeat a
*perfect section*, one piece of deficit 2 and then 7 full pieces, and once in a while a section that lost a full
piece. A search through all chains is too long at this slope, and a finite certificate needs too many states. This
proof mixes the two.

- A *letter* is a run of g perfect sections and then a section that lost one, two or three full pieces, or an irregular
  one (pieces of deficit 2 and 1, then 7 full pieces).
- A *context* is a word w of letters with a number G(w), the most that can still be gained after w. The certificate
  is 75 contexts, nothing else.
- From every context the search follows all continuations, piece by piece, as long as no rotation class is visited
  twice. A continuation is finished when it has gained at most G(w) - G(w') and its last letters are those of a
  context w'.
- All other steps go back to the context without letters. That this is allowed is a small check on neighbouring
  letters, `pairsOk`: such a detour always costs more than it can give back. It holds because b = 7.68836 is small
  enough; with b = 7.87 it would fail.

The files:

- `LazyEval.lean` has the search and `pairsOk`. It imports only `GapEval.lean`, `TropicEval.lean` and Lean's core.
- `LazyFast.lean` has the same search for 11 symbols on 64-bit words, about three times faster. Every task works on its
  own copy of the contexts; with shared ones the tasks slow each other down.
- `LazyTable.lean`, `LazySound.lean`, `LazySim.lean`, `LazyWord.lean` and `LazyFastSound.lean` prove, in the kernel, that a
  successful run gives the window inequality of Theorem C, and so the bound (`covers_length_ge_of_runL`). For the
  slower search the proof is for every n from 8 to 15 (`covers_length_ge_of_check`).
- `LazyN11.lean` has the 75 contexts, runs the search with `native_decide` and states the bound. The slope and
  constant are (cn, bn, q) = (9418, 768836, 100000).

`TropicEval`, `GapEval`, `LazyEval` and `LazyFast` are built with `precompileModules = true`, so the search runs as native
code and not in the interpreter. It is split into 8,676 tasks (`Task.spawn`), which use all cores. The files use no
`partial`, `unsafe`, `extern` or `implemented_by`.

## How the contexts were found

`search/search.cpp` starts from a list of gap words that cannot occur (`search/words.txt`) and computes, on the tree of
these words, the most that can be gained with at most 60 more letters if only the end of the word is remembered.
This gives the numbers G. Then it does the same search as the Lean program and writes the contexts it used:

    g++ -O3 -march=native -fopenmp -std=c++17 search.cpp -o search
    WF=words.txt CTX=contexts.txt TM=20000 ./search 11 3 9300 9418 100000 60 0 1000000000000 3.75
    python3 contexts.py contexts.txt contexts.lean.txt

It takes 12 minutes on 4 cores. Nothing is assumed about this program: if a number G were too small, the Lean check
would return `false`.

## Build

    lake exe cache get
    lake build AlmanacSolution

On 4 cores the search in `LazyN11.lean` takes 17 minutes (63 minutes of processor time); the build needs about 7 GB of
memory. `AlmanacSubmission.lower_eleven` depends on the axioms `propext`, `Classical.choice`, `Quot.sound` and
`LazyN11.run_eq._native.native_decide.ax_1_1`, the last one from `native_decide`.

NanoDa accepts the full export (13,996 declarations), with that axiom permitted, and so does `lake comparator`
with Lean's own kernel.

## Credits

The proof rests on Jakub Halfar's Theorem C and on Stefan Djokovic's `LowerBounds/TropicSound.lean`, his soundness
theorem for collision-automaton certificates (Almanac [b/62](https://superpermutations.com/b/62),
github.com/StefanDjokovic/superpermutation-almanac-lean at commit 8d7d584). The new files are the eight `Lazy*.lean`
files and the search programs; `GapEval.lean`, `GapSound.lean` and `GapSim.lean` are from our proof for 12 symbols, and
`TropicEval.lean`, `LowerBounds/TropicNative.lean` and `LowerBounds/TropicFast.lean` from our proof at n = 13 (b/69).

The project also includes Lean files by Jay Pantone, Zach Hunter, Uku Raudvere, Xiaolong Liu, Jakub Halfar and
Stefan Djokovic; `NOTICE` and `SOURCES.tsv` say which files come from where. The method, the contexts, the search
programs and this text were made by Claude (Anthropic) under Bruno Bucciotti's direction.
