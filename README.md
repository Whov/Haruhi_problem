# S(8) ≥ 46,137

A Lean 4.35.0 proof that every superpermutation on 8 symbols has at least 46,137 letters
(`AlmanacSubmission.lower_eight : Almanac.LowerBoundAt 8 46137`). It builds on the proof of 46,135 by
Osman Kaan Cesur ([Almanac b/74](https://superpermutations.com/b/74)) and goes one letter beyond our own 46,136, with the same method and a faster checker.

The certificates are checked with `native_decide`. Everything else uses only `propext`, `Classical.choice` and `Quot.sound`.

## What is new and what is not

Jakub Halfar's Theorem N turns a short word into a family of disjoint chains. Osman Kaan Cesur's project
([superpermutation-46135](https://github.com/osmankaancesur/superpermutation-46135)) puts that family in a form that a program can
search (rows, links, costs, relabelling, tables) and proves 46,135 from it. This project keeps those files and replaces the
final search. The new modules are `PricedCut`, `PricedBridge`, `PModel`, `PWalk`, `PFast`, `PClose`, `PCheck`, `PSound`, `PStart`,
`PNumbers`, `PComp`, `PFastC`, `PCloseC`, `PSearch`, the checker with a memory (`PMach*`, `PFlat*`), `Final137` and the certificate files.

## The proof

A *block* is a rotation class of permutations, 5,040 in all. A *row* is a run of up to 7 blocks joined by overlaps of 6 letters; a
row of 7 - h blocks has h *holes*. A *chain* is a sequence of rows joined by overlaps of 5 letters.

1. A word with at most 46,136 letters gives q disjoint chains that together use every block exactly once, with a total cost of
   at most 771 (each chain and each hole costs something, `numbersOK` lists the few numbers used).
2. Give every block a price such that the prices of all free blocks add up to about 0. The scores of the q chains then add up to
   a fixed number T whatever the prices are, so some chain has a score of at least T/q.
3. Take that chain and cut it at the last minimum of its partial sums, counted at one fixed price per hole. The part before the cut gains
   nothing, and after it all partial sums are positive. Up to relabelling the letters there are only few ways to go on for the next 36 to 62 rows: the
   *starts*. Lean checks by itself that the list of starts is complete (`complete…`).
4. Each start has its own certificate: a price per hole and a price for every block, tuned so that the blocks which good chains
   like to use are expensive. A search in Lean (`closed`) shows with these prices that no stretch of the blocks that are left scores more
   than G, that the two ends of the first chain add at most L and U, and that start + L + U + (q - 1) G < T. So no family has this start.
5. The search has a memory. After every finished row it stores the last block, the score reached (plus the slack that was left when nothing
   better was found) and how many of the last rows, at most 8, held blocks that mattered for the result. A later path that ends in the same block with
   the same last rows and no better score is skipped. `flat_all` proves that nothing is lost this way. It makes the search visit about 6
   times fewer states.

The cases are one file each: `One`, `Two`, `Three`, `Four`, `FiveC` (5 chains; `Five` is an older file), `Six`, `Seven` and `Eight` (8 or more).

The prices were found outside Lean by a C++ program; nothing about how they were found is assumed. A certificate file holds
them as text, up to 400 starts per file. `readAll` turns the text into certificates.

## Size

48,090 starts with one certificate each: 21,226 for 1 chain, 11,479 for 2, 7,009 for 3, 3,736 for 4, 2,858 for 5, 1,087 for 6, 358 for 7, 337 for 8 or more. They are in 230 files,
so `#print axioms` lists 239 evaluations by `native_decide`: one per certificate file, one per list of starts (8) and `numbers_ok`.
A clean build of this package (Mathlib already compiled) took about 2 hours 25 minutes on a cloud machine with 4 virtual processors, 9.1 core-hours in all, so about 1 hour 10 minutes
on 8 processors. (The machine restarted once in between; the build then went on where it was, and the pause is not counted.)

Build with `lake exe cache get` and `lake build AlmanacSolution`.
