import LowerPortfolio

/-- The submitted maximum improves the reviewed Almanac #65 bound at every n in scope.
    This is a comparator for the reviewer and is not a second submission entry. -/
theorem lower_portfolio_strict_over_almanac65 (n : Nat) (hn : 15 ≤ n) :
    GeneralThree.secondBound n < LowerPortfolio.lower n := by
  apply lt_of_lt_of_le (Entry551.strict n hn)
  unfold LowerPortfolio.lower
  exact le_max_left _ _

#print axioms lower_portfolio_strict_over_almanac65
