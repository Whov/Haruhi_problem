import Fast535
namespace Fast535
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
theorem hit20 : Hit 6 19 := by unfold Hit; decide +kernel
theorem hit26 : Hit 8 25 := by unfold Hit; decide +kernel
theorem hit32 : Hit 10 84 := by unfold Hit; decide +kernel
#print axioms hit20
end Fast535
