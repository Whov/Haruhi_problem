import Ledger558
import P5_0
import P5_1
import P5_2
import P5_3
import P5_4
import P5_5
import P5_6
import P5_7
set_option maxRecDepth 30000
namespace Chart558.Local5_0
open Chart558.W5_0
theorem strict : rowCost 14 a+0 < rowCost 14 b+0 := by decide +kernel
theorem occupied_a : occupied 16 false 0 0 := by decide
theorem occupied_b : ∀ bit, occupied 16 bit 0 0 := by decide
#print axioms strict
end Chart558.Local5_0
namespace Chart558.Local5_1
open Chart558.W5_1
theorem strict : rowCost 14 a+0 < rowCost 14 b+0 := by decide +kernel
theorem occupied_a : occupied 16 false 0 0 := by decide
theorem occupied_b : occupied 16 false 0 0 := by decide
#print axioms strict
end Chart558.Local5_1
namespace Chart558.Local5_2
open Chart558.W5_2
theorem strict : rowCost 14 a+0 < rowCost 14 b+0 := by decide +kernel
theorem occupied_a : occupied 16 false 0 0 := by decide
theorem occupied_b : occupied 16 false 0 0 := by decide
#print axioms strict
end Chart558.Local5_2
namespace Chart558.Local5_3
open Chart558.W5_3
theorem strict : rowCost 14 a+13 < rowCost 14 b+0 := by decide +kernel
theorem occupied_a : occupied 16 false 13 0 := by decide
theorem occupied_b : occupied 16 false 0 2 := by decide
#print axioms strict
end Chart558.Local5_3
namespace Chart558.Local5_4
open Chart558.W5_4
theorem strict : rowCost 14 a+0 < rowCost 14 b+1 := by decide +kernel
theorem occupied_a : occupied 16 true 0 0 := by decide
theorem occupied_b : occupied 16 false 1 4 := by decide
#print axioms strict
end Chart558.Local5_4
namespace Chart558.Local5_5
open Chart558.W5_5
theorem strict : rowCost 14 a+1 < rowCost 14 b+11 := by decide +kernel
theorem occupied_a : occupied 16 false 1 0 := by decide
theorem occupied_b : occupied 16 false 11 2 := by decide
#print axioms strict
end Chart558.Local5_5
namespace Chart558.Local5_6
open Chart558.W5_6
theorem strict : rowCost 14 a+9 < rowCost 14 b+0 := by decide +kernel
theorem occupied_a : occupied 16 false 9 2 := by decide
theorem occupied_b : occupied 16 false 0 0 := by decide
#print axioms strict
end Chart558.Local5_6
namespace Chart558.Local5_7
open Chart558.W5_7
theorem strict : rowCost 14 a+13 < rowCost 14 b+0 := by decide +kernel
theorem occupied_a : occupied 16 false 13 0 := by decide
theorem occupied_b : occupied 16 false 0 2 := by decide
#print axioms strict
end Chart558.Local5_7
