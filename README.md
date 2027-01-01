# S(8) ≥ 46,134, checked by the kernel alone

A Lean 4.35.0 proof that every superpermutation on 8 symbols has at least 46,134 letters
(`AlmanacSubmission.lower_eight : Almanac.LowerBoundAt 8 46134`). It uses no `native_decide`: `#print axioms` lists only `propext`,
`Classical.choice` and `Quot.sound`. Larger bounds (up to 46,137) are known with `native_decide`; this is one letter more than the best
bound that was checked by the kernel alone before.

## What is new and what is not

Jakub Halfar's Theorem N turns a short word into a family of disjoint chains. Osman Kaan Cesur's project
([superpermutation-46135](https://github.com/osmankaancesur/superpermutation-46135), [Almanac b/74](https://superpermutations.com/b/74)) puts that
family in a form that a program can search (rows, links, costs, relabelling). This project uses those files and adds `PricedCut` and
everything in `K8/` and `Cases/`.

## The proof

A *block* is a rotation class of permutations, 5,040 in all. A *row* is a run of up to 7 blocks joined by overlaps of 6 letters. A *chain* is
a sequence of rows joined by overlaps of 5 letters.

1. A word with at most 46,133 letters gives q disjoint chains that together use every block exactly once, with at most 769 seams (`Rows`).
2. Count 200 for every row and take b0 = 451 for every block missing in it. The sums of the q chains add up to a fixed number, so some chain
   reaches at least T0 = 2064, whatever q is. Cut this chain at the last minimum of its partial sums. After the cut all partial sums are
   positive, and up to relabelling the letters there are only few ways to go on. Most of them die out: no way to go on ever reaches T0
   (`Dead`, `Cases/X*`). What is left are 78 *starts* of 28 rows or more. Lean checks that nothing is missing (`Cover`, `Cases/Cov`).
3. Each start has a certificate: a price for every block that is left and a cost for every row. With them a search shows that
   (a) no stretch of rows in the blocks that are left gains more than G, (b) the way back from the cut gains at most L, (c) every way to go on
   that reaches T0 gains at most U. Together these are less than the chains would have to gain, so no family has this start (`Sound`, `Fin`).
   In all certificates G is at most the cost of a seam, so a further chain never helps, and the certificates for one chain hold for every q.
4. All searches are done by Lean's kernel with numbers only (`Raw`). A state is one number: the used blocks (one bit each), the
   sum so far, the counter for T0 and the last permutation. The blocks are coloured with 88 colours such that the 35 blocks of the next
   possible rows can be compared with the used ones in one multiplication, so all 35 ways to go on are tested at once with about ten
   operations on big numbers. `Lanes`, `Search`, `Step`, `Move` and `Whole` prove that the search is right, `Checks` and `Facts1` to `Facts3`
   that the tables of the 40,320 permutations are right.

The prices were found by a C++ program outside Lean; nothing about how they were found is assumed. The ideas to choose prices that keep the
search small, to test all next rows at once and to use one list for every number of chains come from our proof for 7 symbols.

## Size

78 certificates and 257 starts that die out, in about 1,300 theorems checked by `decide +kernel`: 58 million states of the gap search plus 9 million nodes of the
other searches. On our machine Lean needed about 5 hours of processor time for everything in `Cases/`, and NanoDa about 4.5 hours.

Build with `lake exe cache get` and `lake build AlmanacSolution`. One theorem needs up to 3 GB of memory of its own.
