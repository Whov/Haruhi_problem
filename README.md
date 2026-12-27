# S(12) ≥ 522,622,408

A Lean 4.35.0 proof that every superpermutation on 12 symbols has at least 522,622,408 letters
(`AlmanacSubmission.lower_twelve : Almanac.LowerBoundAt 12 522622408`). The previous record,
522,622,407, is [Almanac b/61](https://superpermutations.com/b/61) by Stefan Djokovic, checked by the kernel.

This proof uses `native_decide` once, in `GapN12.lean`: compiled code rebuilds a certificate with
6,841,291 states and checks it. All other steps are checked by the kernel.

## What is new and what is not

Jakub Halfar's Theorem C turns an inequality about chains of pieces, with a slope c, into a bound on S(n).
Stefan Djokovic's `LowerBounds/TropicSound.lean` ([Almanac b/62](https://superpermutations.com/b/62)) proves
that inequality from a finite certificate, a collision automaton with a potential on its states. Both files are
used here unchanged. This proof uses Theorem C as it stands, and from `TropicSound.lean` the reading of a
chain as a list of seams, the walk of a word of pieces, the window flag and several lemmas about them.

The certificate format is new. In the earlier format one step of the automaton is one partial piece, and near the
limit it needs too many states: slope 0.04423 took 2,113,846 states, and by our estimate the slope needed for
one more letter would take hundreds of millions. The hardest chains are very regular, though. They repeat a
*perfect section*, one piece of deficit 2 and then 8 full pieces, and once in a while a *short section* with one full
piece less. A step of the new certificate is a whole gap: g perfect sections, then a short one.

| slope c | states, one step per piece | states, one step per gap |
|---|---:|---:|
| 0.04423 | 2,113,846 | 114,396 |
| 0.04426 | | 960,720 |
| 0.04428245 (here) | | 6,841,291 |

The states are the nodes of a tree of gap words. Each node has a limit: how many pieces of perfect sections can
still follow its word before a rotation class is visited twice. Everything else (other seams, other deficits, sections
that lose two pieces or more) goes back to the root. That this is allowed is a small check on pairs of neighbouring
letters, `pairsOk`: such a detour always costs more than it can give back.

- `GapEval.lean` imports only Lean's core and `TropicEval.lean` (for its functions on words written as numbers).
  `build` makes the certificate (tree, failure links, limits, potentials) from its gap words, and `check` tests
  every condition. Nothing is assumed about `build`: if it were wrong, `check` would return `false`.
- `GapSound.lean` and `GapSim.lean` prove, in the kernel, that `check p T D = true` gives the window inequality of
  Theorem C, and so the bound (`covers_length_ge_of_check`). The proof is for every n from 6 to 15, not only 12.
- `GapN12/` has the gap words as compressed text (367,488 words, 4.3 MB).
- `GapN12.lean` runs the check with `native_decide` and states the bound. The slope and constant are
  (cn, bn, q) = (4428245, 346800000, 100000000).

`TropicEval` and `GapEval` are built with `precompileModules = true`, so the check runs as native code and not in
the interpreter. They use no `partial`, `unsafe`, `extern` or `implemented_by`.

## How the certificate was found

`search/search.cpp` keeps the tree of gap words and, for each node, the best gain that can still follow
(policy iteration). A loop with positive gain cannot go on forever, because it must visit a rotation class twice, so
the collision in it that adds the fewest new nodes becomes a new gap word. This repeats until no positive loop is
left. The slope is raised in small steps, each starting from the words of the step before.
`search/lean_files.py` writes the Lean files. The last steps:

    g++ -O3 -march=native -fopenmp -std=c++17 search.cpp -o search
    ./search 12 442600 10000000 w4426.txt w4425.txt
    ./search 12 442700 10000000 w4427.txt w4426.txt
    CF=0.0008 ./search 12 4428250 100000000 w442825.txt w4427.txt
    CF=0.0004 INMAX=15 ./search 12 4428245 100000000 w4428245.txt w442825.txt.part

An intermediate slope need not be finished: the words saved in `.part` files are a good start for the next one. We
used the words of 0.0442825 that way, and closed at the slightly lower slope that is enough.
The steps after 0.04426 took about two hours on 4 cores.

## Build

    lake exe cache get
    lake build AlmanacSolution

On our 4-core machine the build takes 9 minutes after the first build of the libraries, nearly all of it the
`native_decide` step (one thread; the Lean process takes about 7.5 GB, most of it Mathlib's files mapped into
memory). `#print axioms` lists `propext`, `Classical.choice`, `Quot.sound` and
`GapN12.run_eq._native.native_decide.ax_1_1`, the one native check. NanoDa replays the export (13,822
declarations) with these four axioms, and `lake comparator` accepts the solution.

## Credits

The proof rests on Jakub Halfar's Theorem C and on Stefan Djokovic's `LowerBounds/TropicSound.lean`, his soundness
theorem for collision-automaton certificates (Almanac [b/62](https://superpermutations.com/b/62),
github.com/StefanDjokovic/superpermutation-almanac-lean at commit 8d7d584). The new files are `GapEval.lean`,
`GapSound.lean`, `GapSim.lean`, `GapN12.lean`, `GapN12/` and the search programs; `TropicEval.lean`,
`LowerBounds/TropicNative.lean` and `LowerBounds/TropicFast.lean` are from our earlier work at n = 13.

The project also includes Lean files by Jay Pantone, Zach Hunter, Uku Raudvere, Xiaolong Liu, Jakub Halfar and
Stefan Djokovic; `NOTICE` and `SOURCES.tsv` say which files come from where. The certificate format, the
certificate, the search programs and this text were made by Claude (Anthropic) under Bruno Bucciotti's direction.
