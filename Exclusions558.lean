import Clean558
import Audit558
set_option maxRecDepth 30000
namespace Chart558.Ex5_0
theorem local_exclusion (last : Bool) :
    ¬ Clean 16 ((program 5 Chart558.P5_0.word last).flatMap expand) := by
  cases last
  · exact excluded 16 _ 0 1740 0 0 0 0 false false Chart558.W5_0.a Chart558.W5_0.b
      Chart558.P5_0.prefixa0 Chart558.P5_0.prefixb0 Chart558.P5_0.bita0 Chart558.P5_0.bitb0
      Chart558.Local5_0.occupied_a (Chart558.Local5_0.occupied_b false) Chart558.Local5_0.strict Chart558.W5_0.repeat_eq
  · exact excluded 16 _ 0 1740 0 0 0 0 false true Chart558.W5_0.a Chart558.W5_0.b
      Chart558.P5_0.prefixa1 Chart558.P5_0.prefixb1 Chart558.P5_0.bita1 Chart558.P5_0.bitb1
      Chart558.Local5_0.occupied_a (Chart558.Local5_0.occupied_b true) Chart558.Local5_0.strict Chart558.W5_0.repeat_eq
#print axioms local_exclusion
end Chart558.Ex5_0
namespace Chart558.Ex5_1
theorem local_exclusion (last : Bool) :
    ¬ Clean 16 ((program 5 Chart558.P5_1.word last).flatMap expand) := by
  cases last
  · exact excluded 16 _ 0 1740 0 0 0 0 false false Chart558.W5_1.a Chart558.W5_1.b
      Chart558.P5_1.prefixa0 Chart558.P5_1.prefixb0 Chart558.P5_1.bita0 Chart558.P5_1.bitb0
      Chart558.Local5_1.occupied_a Chart558.Local5_1.occupied_b Chart558.Local5_1.strict Chart558.W5_1.repeat_eq
  · exact excluded 16 _ 0 1740 0 0 0 0 false false Chart558.W5_1.a Chart558.W5_1.b
      Chart558.P5_1.prefixa1 Chart558.P5_1.prefixb1 Chart558.P5_1.bita1 Chart558.P5_1.bitb1
      Chart558.Local5_1.occupied_a Chart558.Local5_1.occupied_b Chart558.Local5_1.strict Chart558.W5_1.repeat_eq
#print axioms local_exclusion
end Chart558.Ex5_1
namespace Chart558.Ex5_2
theorem local_exclusion (last : Bool) :
    ¬ Clean 16 ((program 5 Chart558.P5_2.word last).flatMap expand) := by
  cases last
  · exact excluded 16 _ 0 1740 0 0 0 0 false false Chart558.W5_2.a Chart558.W5_2.b
      Chart558.P5_2.prefixa0 Chart558.P5_2.prefixb0 Chart558.P5_2.bita0 Chart558.P5_2.bitb0
      Chart558.Local5_2.occupied_a Chart558.Local5_2.occupied_b Chart558.Local5_2.strict Chart558.W5_2.repeat_eq
  · exact excluded 16 _ 0 1740 0 0 0 0 false false Chart558.W5_2.a Chart558.W5_2.b
      Chart558.P5_2.prefixa1 Chart558.P5_2.prefixb1 Chart558.P5_2.bita1 Chart558.P5_2.bitb1
      Chart558.Local5_2.occupied_a Chart558.Local5_2.occupied_b Chart558.Local5_2.strict Chart558.W5_2.repeat_eq
#print axioms local_exclusion
end Chart558.Ex5_2
namespace Chart558.Ex5_3
theorem local_exclusion (last : Bool) :
    ¬ Clean 16 ((program 5 Chart558.P5_3.word last).flatMap expand) := by
  cases last
  · exact excluded 16 _ 52 1739 13 0 0 2 false false Chart558.W5_3.a Chart558.W5_3.b
      Chart558.P5_3.prefixa0 Chart558.P5_3.prefixb0 Chart558.P5_3.bita0 Chart558.P5_3.bitb0
      Chart558.Local5_3.occupied_a Chart558.Local5_3.occupied_b Chart558.Local5_3.strict Chart558.W5_3.repeat_eq
  · exact excluded 16 _ 52 1739 13 0 0 2 false false Chart558.W5_3.a Chart558.W5_3.b
      Chart558.P5_3.prefixa1 Chart558.P5_3.prefixb1 Chart558.P5_3.bita1 Chart558.P5_3.bitb1
      Chart558.Local5_3.occupied_a Chart558.Local5_3.occupied_b Chart558.Local5_3.strict Chart558.W5_3.repeat_eq
#print axioms local_exclusion
end Chart558.Ex5_3
namespace Chart558.Ex5_4
theorem local_exclusion (last : Bool) :
    ¬ Clean 16 ((program 5 Chart558.P5_4.word last).flatMap expand) := by
  cases last
  · exact excluded 16 _ 52 1738 0 1 0 4 true false Chart558.W5_4.a Chart558.W5_4.b
      Chart558.P5_4.prefixa0 Chart558.P5_4.prefixb0 Chart558.P5_4.bita0 Chart558.P5_4.bitb0
      Chart558.Local5_4.occupied_a Chart558.Local5_4.occupied_b Chart558.Local5_4.strict Chart558.W5_4.repeat_eq
  · exact excluded 16 _ 52 1738 0 1 0 4 true false Chart558.W5_4.a Chart558.W5_4.b
      Chart558.P5_4.prefixa1 Chart558.P5_4.prefixb1 Chart558.P5_4.bita1 Chart558.P5_4.bitb1
      Chart558.Local5_4.occupied_a Chart558.Local5_4.occupied_b Chart558.Local5_4.strict Chart558.W5_4.repeat_eq
#print axioms local_exclusion
end Chart558.Ex5_4
namespace Chart558.Ex5_5
theorem local_exclusion (last : Bool) :
    ¬ Clean 16 ((program 5 Chart558.P5_5.word last).flatMap expand) := by
  cases last
  · exact excluded 16 _ 26 7745 1 11 0 2 false false Chart558.W5_5.a Chart558.W5_5.b
      Chart558.P5_5.prefixa0 Chart558.P5_5.prefixb0 Chart558.P5_5.bita0 Chart558.P5_5.bitb0
      Chart558.Local5_5.occupied_a Chart558.Local5_5.occupied_b Chart558.Local5_5.strict Chart558.W5_5.repeat_eq
  · exact excluded 16 _ 26 7745 1 11 0 2 false false Chart558.W5_5.a Chart558.W5_5.b
      Chart558.P5_5.prefixa1 Chart558.P5_5.prefixb1 Chart558.P5_5.bita1 Chart558.P5_5.bitb1
      Chart558.Local5_5.occupied_a Chart558.Local5_5.occupied_b Chart558.Local5_5.strict Chart558.W5_5.repeat_eq
#print axioms local_exclusion
end Chart558.Ex5_5
namespace Chart558.Ex5_6
theorem local_exclusion (last : Bool) :
    ¬ Clean 16 ((program 5 Chart558.P5_6.word last).flatMap expand) := by
  cases last
  · exact excluded 16 _ 8 5100 9 0 2 0 false false Chart558.W5_6.a Chart558.W5_6.b
      Chart558.P5_6.prefixa0 Chart558.P5_6.prefixb0 Chart558.P5_6.bita0 Chart558.P5_6.bitb0
      Chart558.Local5_6.occupied_a Chart558.Local5_6.occupied_b Chart558.Local5_6.strict Chart558.W5_6.repeat_eq
  · exact excluded 16 _ 8 5100 9 0 2 0 false false Chart558.W5_6.a Chart558.W5_6.b
      Chart558.P5_6.prefixa1 Chart558.P5_6.prefixb1 Chart558.P5_6.bita1 Chart558.P5_6.bitb1
      Chart558.Local5_6.occupied_a Chart558.Local5_6.occupied_b Chart558.Local5_6.strict Chart558.W5_6.repeat_eq
#print axioms local_exclusion
end Chart558.Ex5_6
namespace Chart558.Ex5_7
theorem local_exclusion (last : Bool) :
    ¬ Clean 16 ((program 5 Chart558.P5_7.word last).flatMap expand) := by
  cases last
  · exact excluded 16 _ 52 1739 13 0 0 2 false false Chart558.W5_7.a Chart558.W5_7.b
      Chart558.P5_7.prefixa0 Chart558.P5_7.prefixb0 Chart558.P5_7.bita0 Chart558.P5_7.bitb0
      Chart558.Local5_7.occupied_a Chart558.Local5_7.occupied_b Chart558.Local5_7.strict Chart558.W5_7.repeat_eq
  · exact excluded 16 _ 52 1739 13 0 0 2 false false Chart558.W5_7.a Chart558.W5_7.b
      Chart558.P5_7.prefixa1 Chart558.P5_7.prefixb1 Chart558.P5_7.bita1 Chart558.P5_7.bitb1
      Chart558.Local5_7.occupied_a Chart558.Local5_7.occupied_b Chart558.Local5_7.strict Chart558.W5_7.repeat_eq
#print axioms local_exclusion
end Chart558.Ex5_7
namespace Chart558.Ex6_0
theorem local_exclusion (last : Bool) :
    ¬ Clean 19 ((program 6 Chart558.P6_0.word last).flatMap expand) := by
  cases last
  · exact excluded 19 _ 0 1558 0 0 0 0 false false Chart558.W6_0.a Chart558.W6_0.b
      Chart558.P6_0.prefixa0 Chart558.P6_0.prefixb0 Chart558.P6_0.bita0 Chart558.P6_0.bitb0
      Chart558.Local6_0.occupied_a (Chart558.Local6_0.occupied_b false) Chart558.Local6_0.strict Chart558.W6_0.repeat_eq
  · exact excluded 19 _ 0 1558 0 0 0 0 false true Chart558.W6_0.a Chart558.W6_0.b
      Chart558.P6_0.prefixa1 Chart558.P6_0.prefixb1 Chart558.P6_0.bita1 Chart558.P6_0.bitb1
      Chart558.Local6_0.occupied_a (Chart558.Local6_0.occupied_b true) Chart558.Local6_0.strict Chart558.W6_0.repeat_eq
#print axioms local_exclusion
end Chart558.Ex6_0
namespace Chart558.Ex6_1
theorem local_exclusion (last : Bool) :
    ¬ Clean 19 ((program 6 Chart558.P6_1.word last).flatMap expand) := by
  cases last
  · exact excluded 19 _ 0 1558 0 0 0 0 false false Chart558.W6_1.a Chart558.W6_1.b
      Chart558.P6_1.prefixa0 Chart558.P6_1.prefixb0 Chart558.P6_1.bita0 Chart558.P6_1.bitb0
      Chart558.Local6_1.occupied_a Chart558.Local6_1.occupied_b Chart558.Local6_1.strict Chart558.W6_1.repeat_eq
  · exact excluded 19 _ 0 1558 0 0 0 0 false false Chart558.W6_1.a Chart558.W6_1.b
      Chart558.P6_1.prefixa1 Chart558.P6_1.prefixb1 Chart558.P6_1.bita1 Chart558.P6_1.bitb1
      Chart558.Local6_1.occupied_a Chart558.Local6_1.occupied_b Chart558.Local6_1.strict Chart558.W6_1.repeat_eq
#print axioms local_exclusion
end Chart558.Ex6_1
namespace Chart558.Ex6_2
theorem local_exclusion (last : Bool) :
    ¬ Clean 19 ((program 6 Chart558.P6_2.word last).flatMap expand) := by
  cases last
  · exact excluded 19 _ 0 1558 0 0 0 0 false false Chart558.W6_2.a Chart558.W6_2.b
      Chart558.P6_2.prefixa0 Chart558.P6_2.prefixb0 Chart558.P6_2.bita0 Chart558.P6_2.bitb0
      Chart558.Local6_2.occupied_a Chart558.Local6_2.occupied_b Chart558.Local6_2.strict Chart558.W6_2.repeat_eq
  · exact excluded 19 _ 0 1558 0 0 0 0 false false Chart558.W6_2.a Chart558.W6_2.b
      Chart558.P6_2.prefixa1 Chart558.P6_2.prefixb1 Chart558.P6_2.bita1 Chart558.P6_2.bitb1
      Chart558.Local6_2.occupied_a Chart558.Local6_2.occupied_b Chart558.Local6_2.strict Chart558.W6_2.repeat_eq
#print axioms local_exclusion
end Chart558.Ex6_2
namespace Chart558.Ex6_3
theorem local_exclusion (last : Bool) :
    ¬ Clean 19 ((program 6 Chart558.P6_3.word last).flatMap expand) := by
  cases last
  · exact excluded 19 _ 75 1557 16 0 0 2 false false Chart558.W6_3.a Chart558.W6_3.b
      Chart558.P6_3.prefixa0 Chart558.P6_3.prefixb0 Chart558.P6_3.bita0 Chart558.P6_3.bitb0
      Chart558.Local6_3.occupied_a Chart558.Local6_3.occupied_b Chart558.Local6_3.strict Chart558.W6_3.repeat_eq
  · exact excluded 19 _ 75 1557 16 0 0 2 false false Chart558.W6_3.a Chart558.W6_3.b
      Chart558.P6_3.prefixa1 Chart558.P6_3.prefixb1 Chart558.P6_3.bita1 Chart558.P6_3.bitb1
      Chart558.Local6_3.occupied_a Chart558.Local6_3.occupied_b Chart558.Local6_3.strict Chart558.W6_3.repeat_eq
#print axioms local_exclusion
end Chart558.Ex6_3
namespace Chart558.Ex6_4
theorem local_exclusion (last : Bool) :
    ¬ Clean 19 ((program 6 Chart558.P6_4.word last).flatMap expand) := by
  cases last
  · exact excluded 19 _ 75 1557 16 0 0 2 false false Chart558.W6_4.a Chart558.W6_4.b
      Chart558.P6_4.prefixa0 Chart558.P6_4.prefixb0 Chart558.P6_4.bita0 Chart558.P6_4.bitb0
      Chart558.Local6_4.occupied_a Chart558.Local6_4.occupied_b Chart558.Local6_4.strict Chart558.W6_4.repeat_eq
  · exact excluded 19 _ 75 1557 16 0 0 2 false false Chart558.W6_4.a Chart558.W6_4.b
      Chart558.P6_4.prefixa1 Chart558.P6_4.prefixb1 Chart558.P6_4.bita1 Chart558.P6_4.bitb1
      Chart558.Local6_4.occupied_a Chart558.Local6_4.occupied_b Chart558.Local6_4.strict Chart558.W6_4.repeat_eq
#print axioms local_exclusion
end Chart558.Ex6_4
namespace Chart558.Ex6_5
theorem local_exclusion (last : Bool) :
    ¬ Clean 19 ((program 6 Chart558.P6_5.word last).flatMap expand) := by
  cases last
  · exact excluded 19 _ 1 8887 9 7 0 2 false false Chart558.W6_5.a Chart558.W6_5.b
      Chart558.P6_5.prefixa0 Chart558.P6_5.prefixb0 Chart558.P6_5.bita0 Chart558.P6_5.bitb0
      Chart558.Local6_5.occupied_a Chart558.Local6_5.occupied_b Chart558.Local6_5.strict Chart558.W6_5.repeat_eq
  · exact excluded 19 _ 1 8887 9 7 0 2 false false Chart558.W6_5.a Chart558.W6_5.b
      Chart558.P6_5.prefixa1 Chart558.P6_5.prefixb1 Chart558.P6_5.bita1 Chart558.P6_5.bitb1
      Chart558.Local6_5.occupied_a Chart558.Local6_5.occupied_b Chart558.Local6_5.strict Chart558.W6_5.repeat_eq
#print axioms local_exclusion
end Chart558.Ex6_5
namespace Chart558.Ex6_6
theorem local_exclusion (last : Bool) :
    ¬ Clean 19 ((program 6 Chart558.P6_6.word last).flatMap expand) := by
  cases last
  · exact excluded 19 _ 75 1556 0 1 0 4 true false Chart558.W6_6.a Chart558.W6_6.b
      Chart558.P6_6.prefixa0 Chart558.P6_6.prefixb0 Chart558.P6_6.bita0 Chart558.P6_6.bitb0
      Chart558.Local6_6.occupied_a Chart558.Local6_6.occupied_b Chart558.Local6_6.strict Chart558.W6_6.repeat_eq
  · exact excluded 19 _ 75 1556 0 1 0 4 true false Chart558.W6_6.a Chart558.W6_6.b
      Chart558.P6_6.prefixa1 Chart558.P6_6.prefixb1 Chart558.P6_6.bita1 Chart558.P6_6.bitb1
      Chart558.Local6_6.occupied_a Chart558.Local6_6.occupied_b Chart558.Local6_6.strict Chart558.W6_6.repeat_eq
#print axioms local_exclusion
end Chart558.Ex6_6
namespace Chart558.Ex6_7
theorem local_exclusion (last : Bool) :
    ¬ Clean 19 ((program 6 Chart558.P6_7.word last).flatMap expand) := by
  cases last
  · exact excluded 19 _ 10 4506 12 0 2 0 false false Chart558.W6_7.a Chart558.W6_7.b
      Chart558.P6_7.prefixa0 Chart558.P6_7.prefixb0 Chart558.P6_7.bita0 Chart558.P6_7.bitb0
      Chart558.Local6_7.occupied_a Chart558.Local6_7.occupied_b Chart558.Local6_7.strict Chart558.W6_7.repeat_eq
  · exact excluded 19 _ 10 4506 12 0 2 0 false false Chart558.W6_7.a Chart558.W6_7.b
      Chart558.P6_7.prefixa1 Chart558.P6_7.prefixb1 Chart558.P6_7.bita1 Chart558.P6_7.bitb1
      Chart558.Local6_7.occupied_a Chart558.Local6_7.occupied_b Chart558.Local6_7.strict Chart558.W6_7.repeat_eq
#print axioms local_exclusion
end Chart558.Ex6_7
namespace Chart558.Ex6_8
theorem local_exclusion (last : Bool) :
    ¬ Clean 19 ((program 6 Chart558.P6_8.word last).flatMap expand) := by
  cases last
  · exact excluded 19 _ 42 12955 3 8 0 1 false false Chart558.W6_8.a Chart558.W6_8.b
      Chart558.P6_8.prefixa0 Chart558.P6_8.prefixb0 Chart558.P6_8.bita0 Chart558.P6_8.bitb0
      Chart558.Local6_8.occupied_a Chart558.Local6_8.occupied_b Chart558.Local6_8.strict Chart558.W6_8.repeat_eq
  · exact excluded 19 _ 42 12955 3 8 0 1 false false Chart558.W6_8.a Chart558.W6_8.b
      Chart558.P6_8.prefixa1 Chart558.P6_8.prefixb1 Chart558.P6_8.bita1 Chart558.P6_8.bitb1
      Chart558.Local6_8.occupied_a Chart558.Local6_8.occupied_b Chart558.Local6_8.strict Chart558.W6_8.repeat_eq
#print axioms local_exclusion
end Chart558.Ex6_8
