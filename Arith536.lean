import ArithCell536_1
import ArithCell536_2
import ArithCell536_3
import ArithCoreCell536_4
import ArithCoreCell536_5
import ArithCoreCell536_6
import ArithCoreCell536_7
import ArithCoreCell536_8
import ArithCoreCell536_9
namespace Arith536
theorem main (h i : ℕ) (hh : 3≤h) (hi : i≤6*h) :
    lpos h (posz h (negrot h (negz h (lneg h (e h i))))) = e h (xpow h i) := by
  by_cases b1 : (i = 0)
  · skip
    exact part1 h i hh hi b1
  · skip
    by_cases b23 : (i = 1)
    · skip
      exact part2 h i hh hi b1 b23
    · skip
      by_cases b67 : (i = 2)
      · skip
        exact part3 h i hh hi b1 b23 b67
      · skip
        by_cases b125 : (i < ((6 * h) - 6))
        · skip
          by_cases b126 : ((i % 3) = 0)
          · skip
            exact part4 h i hh hi b1 b23 b67 b125 b126
          · skip
            by_cases b247 : ((i % 3) = 1)
            · skip
              exact part5 h i hh hi b1 b23 b67 b125 b126 b247
            · skip
              exact part6 h i hh hi b1 b23 b67 b125 b126 b247
        · skip
          by_cases b438 : (i = ((6 * h) - 6))
          · skip
            exact part7 h i hh hi b1 b23 b67 b125 b438
          · skip
            by_cases b482 : (i = ((6 * h) - 5))
            · skip
              exact part8 h i hh hi b1 b23 b67 b125 b438 b482
            · skip
              exact part9 h i hh hi b1 b23 b67 b125 b438 b482
#print axioms main
end Arith536
