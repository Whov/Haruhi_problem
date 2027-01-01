# S(7) ≥ 5,899, checked by the kernel alone

A Lean 4.35.0 proof that every superpermutation on 7 symbols has at least 5,899 letters
(`AlmanacSubmission.lower_seven : Almanac.LowerBoundAt 7 5899`). It uses only `propext`, `Classical.choice` and `Quot.sound`:
there is no `native_decide`.

The bound itself is not new: Jakub Halfar proved it first ([b/40](https://superpermutations.com/b/40)) and then 5,900
([b/63](https://superpermutations.com/b/63)), both with `native_decide`. The best bound listed with a kernel-checked proof so far is 5,898.
He also published a proof of 5,899 without `native_decide` ([commit 24b4c25f](https://github.com/jhalfar/superpermutation-almanac-lean), 27 December 2026),
which by his notes needs 111 CPU hours. New here is another method with much smaller certificates: the kernel needs a little over two hours on one processor.

## What is taken from others

Jakub Halfar's Theorem N turns a short word into a family of disjoint chains. The form of that family as rows, links and costs follows Osman Kaan
Cesur's project ([superpermutation-46135](https://github.com/osmankaancesur/superpermutation-46135), n = 8). `NOTICE.md` lists the sources of all files.

## The proof

A *block* is a rotation class of permutations, 720 in all. A *row* is a run of up to 6 blocks joined by overlaps of 5 letters; a row of
6 - h blocks has h *holes*. A *chain* is a sequence of rows joined by overlaps of 4 letters.

1. (`Rows7`) A word of at most 5,898 letters gives q ≥ 1 disjoint chains that use every block exactly once and have few links and holes.
2. (`Close`) Give every block a price such that no 5 blocks in a row cost more than a full row earns back. Then the scores of the q chains add up to a
   fixed number whatever the prices are. With all prices equal (1.5 rows per hole), one chain scores at least 8 rows. Cut it at the last
   minimum of its partial sums: the part before gains nothing, and after it all partial sums are positive.
3. (`Cert`, `Last`) Up to relabelling the letters there are few ways to go on. Most die out before they reach 8 rows. A check in `Cover` shows
   in Lean that the list of the others is complete: 202 paths for one chain and 118 for two or more, of 15 to 21 rows.
4. (`Gap`, `Sound`, `Fin`) Each of these paths has a certificate: a price for every block, chosen such that the blocks which good chains
   like to use are expensive. With them no stretch of the other blocks scores more than G, and the first chain cannot reach what it needs.
   A certificate for two chains also covers every larger number of chains, because G is at most what each further chain costs.

The prices were found by a C++ program outside Lean; nothing about how they were found is assumed.

## Why the kernel can check it

All searches are one function on plain numbers (`Raw`, proved right in `Search`, `Step` and `Whole`). A state is one number that holds the used blocks,
the sums and the last word. All 30 possible next rows are tested at once, with one subtraction of a number of 23,000 bits. A
state costs about 0.1 ms in Lean's kernel. The tables of the 5,040 permutations (`Tab*`) are checked against their definition (`Facts`).

The searches are 2,200 theorems (`by decide +kernel`) in the files `Ev000` to `Ev138`, each of at most 50,000 states. `Nums` holds
the prices, `Jn*` join the parts, and `Last` proves the bound.

## Size

Measured with Lean 4.35.0 on a machine with 4 processors and 15 GB of memory, default stack:

* Clean build of all modules (Mathlib from its cache): 41 minutes; the 139 files `Ev*` take 2.3 hours of processor time in all, 1.5 GB of memory each.
* Export of the theorem: 108 MB, 20 seconds.
* NanoDa 0.4.19 accepts the export (35,612 declarations): 2.5 hours of processor time, under 4 GB of memory with 4 threads.

Build with `lake exe cache get` and `lake build AlmanacSolution`.
