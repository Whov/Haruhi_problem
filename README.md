# S(7) ≥ 5,900, checked by the kernel alone

A Lean 4.35.0 proof that every superpermutation on 7 symbols has at least 5,900 letters
(`AlmanacSubmission.lower_seven : Almanac.LowerBoundAt 7 5900`). It uses only `propext`, `Classical.choice` and `Quot.sound`:
there is no `native_decide`.

The bound itself is not new: Jakub Halfar proved it first ([b/63](https://superpermutations.com/b/63)), with `native_decide`. The best bound
listed with a kernel-checked proof so far is 5,899 ([b/75](https://superpermutations.com/b/75)), whose method is used again here. New are the way
the prices are found, by linear programming, and one argument for a chain that ends early. Without them the check would have been far too long for the kernel.

## What is taken from others

Jakub Halfar's Theorem N turns a short word into a family of disjoint chains. The form of that family as rows, links and costs follows Osman Kaan
Cesur's project ([superpermutation-46135](https://github.com/osmankaancesur/superpermutation-46135), n = 8). `NOTICE.md` lists the sources of all files.

## The proof

A *block* is a rotation class of permutations, 720 in all. A *row* is a run of up to 6 blocks joined by overlaps of 5 letters; a row of
6 - h blocks has h *holes*. A *chain* is a sequence of rows joined by overlaps of 4 letters.

1. (`Rows7`) A word of at most 5,899 letters gives q ≥ 1 disjoint chains that use every block exactly once and have few links and holes.
2. (`Close`) Give every block a price such that no 5 blocks in a row cost more than a full row earns back. Then the scores of the q chains add up to a
   fixed number whatever the prices are. With all prices equal (1.42 rows per hole), one chain scores at least 7.2 rows. Cut it at the last
   minimum of its partial sums: the part before gains nothing, and after it all partial sums are positive.
3. (`Cert`, `Last`) Up to relabelling the letters there are few ways to go on. Most die out before they reach 7.2 rows (`Dead`). The others
   begin with one of 497 paths of up to 15 rows, some of them cut further. A check in `Cover`, cut into parts by `Cut`, shows in Lean that the list is complete.
4. (`Gap`, `Sound`, `Fin`) Each of these paths has a certificate: a price for every block, chosen such that the blocks which good chains
   like to use are expensive. With them no stretch of the other blocks scores more than G, and the first chain cannot reach what it needs.
   There are 613 certificates. Each covers every number of chains, because G is at most what each further chain costs.
5. (`Stop`) One chain of 13 rows reaches 7.2 rows with no way to go on, and no prices of the kind in step 4 exclude it. If nothing comes before its
   first row, the number of blocks is wrong. If something does, that part has to gain a full row less, and then a certificate exists.

The prices were found by a program outside Lean: a linear program for the 720 prices whose conditions are added as a search finds them violated,
followed by more linear programs that lower the number of states of the check. Nothing about how they were found is assumed.

## Why the kernel can check it

All searches are one function on plain numbers (`Raw`, proved right in `Search`, `Step` and `Whole`). A state is one number that holds the used blocks,
the sums and the last word. All 30 possible next rows are tested at once, with one subtraction of a number of 23,000 bits. A
state costs about 0.1 ms in Lean's kernel. The tables of the 5,040 permutations (`Tab*`) are checked against their definition (`Facts`).

The searches have 125 million states in all. They are 1,187 evaluations (`by decide +kernel`) in the files `Ev000` to `Ev232`, each of at most 110,000
states. `Nums0` holds the prices, `Jn*` join the parts, `Cv*` check that the list of paths is complete, and `Last` proves the bound.

## Size

Measured with Lean 4.35.0 on a machine with 4 processors and 15 GB of memory, default stack:

* All modules compiled with Lean 4.35.0 (Mathlib from its cache): the 233 files `Ev*` take 4.9 hours of processor time in all, about 80 minutes with
  4 files at a time, each with up to 3 GB of memory of its own; the 4 files `Cv0` to `Cv3` take 11 minutes of processor time.
* Export of the theorem: 116 MB, 22 seconds.
* NanoDa 0.4.19 accepts the export (39,464 declarations): 5.7 hours of processor time, 93 minutes with 4 threads, about 8 GB of memory.

Build with `lake exe cache get` and `lake build AlmanacSolution`.
