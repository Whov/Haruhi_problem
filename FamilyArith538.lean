import FamilyArithCell538_1
import FamilyArithCell538_2
import FamilyArithCell538_3
import FamilyArithCell538_4
import FamilyArithCell538_5
import FamilyArithCell538_6
import FamilyArithCell538_7
import FamilyArithCell538_8
import FamilyArithCell538_9
import FamilyArithCell538_10
import FamilyArithCell538_11
import FamilyArithCell538_12
import FamilyArithCell538_13
namespace FamilyArith538
theorem main (h i : ℕ) (hh : 5≤h) (hi : i≤3*h) :
    e h (m2 h (rp2 h (lm h (e h (e h i))))) = xp h i := by
  by_cases b1 : (i = 0)
  · skip
    exact part1 h i hh hi b1
  · skip
    by_cases b29 : (i = 1)
    · skip
      exact part2 h i hh hi b1 b29
    · skip
      by_cases b63 : (i = 2)
      · skip
        exact part3 h i hh hi b1 b29 b63
      · skip
        by_cases b103 : (i < ((3 * h) - 6))
        · skip
          by_cases b104 : ((i % 3) = 0)
          · skip
            exact part4 h i hh hi b1 b29 b63 b103 b104
          · skip
            by_cases b178 : ((i % 3) = 1)
            · skip
              exact part5 h i hh hi b1 b29 b63 b103 b104 b178
            · skip
              exact part6 h i hh hi b1 b29 b63 b103 b104 b178
        · skip
          by_cases b359 : (i = ((3 * h) - 6))
          · skip
            exact part7 h i hh hi b1 b29 b63 b103 b359
          · skip
            by_cases b403 : (i = ((3 * h) - 5))
            · skip
              exact part8 h i hh hi b1 b29 b63 b103 b359 b403
            · skip
              by_cases b437 : (i = ((3 * h) - 4))
              · skip
                exact part9 h i hh hi b1 b29 b63 b103 b359 b403 b437
              · skip
                by_cases b474 : (i = ((3 * h) - 3))
                · skip
                  exact part10 h i hh hi b1 b29 b63 b103 b359 b403 b437 b474
                · skip
                  by_cases b508 : (i = ((3 * h) - 2))
                  · skip
                    exact part11 h i hh hi b1 b29 b63 b103 b359 b403 b437 b474 b508
                  · skip
                    by_cases b535 : (i = ((3 * h) - 1))
                    · skip
                      exact part12 h i hh hi b1 b29 b63 b103 b359 b403 b437 b474 b508 b535
                    · skip
                      exact part13 h i hh hi b1 b29 b63 b103 b359 b403 b437 b474 b508 b535
#print axioms main
end FamilyArith538
