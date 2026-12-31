# S(8) ≥ 46,136

A Lean 4.35.0 proof that every superpermutation on 8 symbols has at least 46,136 letters
(`AlmanacSubmission.lower_eight : Almanac.LowerBoundAt 8 46136`). The previous record, 46,135, is by
Osman Kaan Cesur ([Almanac b/74](https://superpermutations.com/b/74)).

The certificates are checked with `native_decide`. Everything else uses only `propext`, `Classical.choice` and `Quot.sound`.

## What is new and what is not

Jakub Halfar's Theorem N turns a short word into a family of disjoint chains. Osman Kaan Cesur's project
([superpermutation-46135](https://github.com/osmankaancesur/superpermutation-46135)) puts that family in a form that a program can
search (rows, links, costs, relabelling, tables) and proves 46,135 from it. This project keeps those files and replaces the
final search. The new modules are `PricedCut`, `PricedBridge`, `PModel`, `PWalk`, `PFast`, `PClose`, `PCheck`, `PSound`, `PStart`,
`PNumbers`, `PComp`, `PFastC`, `PCloseC`, `PSearch`, `Final136` and the certificate files.

## The proof

A *block* is a rotation class of permutations, 5,040 in all. A *row* is a run of up to 7 blocks joined by overlaps of 6 letters; a
row of 7 - h blocks has h *holes*. A *chain* is a sequence of rows joined by overlaps of 5 letters.

1. A word with at most 46,135 letters gives q disjoint chains that together use every block exactly once, with a total cost of
   at most 770 (each chain and each hole costs something, `numbersOK` lists the few numbers used).
2. Give every block a price such that the prices of all free blocks add up to about 0. The scores of the q chains then add up to
   a fixed number T whatever the prices are, so some chain has a score of at least T/q.
3. Take that chain and cut it at the last minimum of its partial sums, counted at one fixed price per hole. The part before the cut gains
   nothing, and after it all partial sums are positive. Up to relabelling the letters there are only few ways to go on for the next 36 to 60 rows: the
   *starts*. Lean checks by itself that the list of starts is complete (`complete…`).
4. Each start has its own certificate: a price per hole and a price for every block, tuned so that the blocks which good chains
   like to use are expensive. A search in Lean (`closed`) shows with these prices that no stretch of the blocks that are left scores more
   than G, that the two ends of the first chain add at most L and U, and that start + L + U + (q - 1) G < T. So no family has this start.

The cases are one file each: `One` (1 chain) to `Seven` (7 chains) and `Eight` (8 or more).

The prices were found outside Lean by a C++ program; nothing about how they were found is assumed. A certificate file holds
them as text, 25 to 50 starts per file. `readAll` turns the text into certificates.

## Size

9,187 starts with one certificate each: 2,833 for 1 chain, 2,531 for 2, 1,205 for 3, 677 for 4, 549 for 5, 366 for 6, 290 for 7, 736 for 8 or more. They are in 372 files,
so `#print axioms` lists 381 evaluations by `native_decide`: one per certificate file, one per list of starts (8) and `numbers_ok`.
A clean build of this package (Mathlib already compiled) took 2 hours 8 minutes on a cloud machine with 4 virtual processors, 8.2 core-hours in all, so about 1 hour
on 8 processors. Each Lean process needs about 2.3 GB of memory.

Build with `lake exe cache get` and `lake build AlmanacSolution`.
