import Cases.Tgt
import Cases.E1_11020301_0
import Cases.E1_11020301_1
import Cases.E1_11020301_2
import Cases.E1_11020301_3
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_11020301 : Head 769 451 1 true p1_11020301 PR1_11020301 4000 3030 0 U1_11020301 333 4088 2866200 48831 := head_ok invOK h1_11020301
theorem G1_11020301 : ∀ r < 5760, RingOK PR1_11020301 4000 3030 U1_11020301 r := rings_all (rings_cat (Hd1_11020301.rows (lo := 0) (n := 343) (by decide) g1_11020301_0) (rings_cat (Hd1_11020301.rows (lo := 343) (n := 553) (by decide) g1_11020301_343) (rings_cat (Hd1_11020301.rows (lo := 896) (n := 1640) (by decide) g1_11020301_896) (rings_cat (Hd1_11020301.rows (lo := 2536) (n := 1834) (by decide) g1_11020301_2536) (Hd1_11020301.rows (lo := 4370) (n := 1390) (by decide) g1_11020301_4370)))))
theorem d1_11020301 : Dead 769 451 (fun k => 1 ≤ k) p1_11020301 := dead_of (by decide) (closed_of Hd1_11020301 G1_11020301 (Hd1_11020301.right (by decide) (by decide) r1_11020301)) _ (fun k h => h) hT1
end K8
