import Mixed535
namespace Mixed535
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
theorem hit17 : Hit 5 30 := by unfold Hit; decide +kernel
theorem hit20 : Hit 6 19 := by unfold Hit; decide +kernel
#print axioms hit17
#print axioms hit20
end Mixed535
