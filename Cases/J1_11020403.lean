import Cases.Tgt
import Cases.E1_11020403_0
import Cases.E1_11020403_1
import Cases.E1_11020403_2
import Cases.E1_11020403_3
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_11020403 : Head 769 451 1 true p1_11020403 PR1_11020403 3650 2664 0 U1_11020403 333 4045 2627350 32515 := head_ok invOK h1_11020403
theorem G1_11020403 : ∀ r < 5760, RingOK PR1_11020403 3650 2664 U1_11020403 r := rings_all (rings_cat (Hd1_11020403.rows (lo := 0) (n := 281) (by decide) g1_11020403_0) (rings_cat (Hd1_11020403.rows (lo := 281) (n := 365) (by decide) g1_11020403_281) (rings_cat (Hd1_11020403.rows (lo := 646) (n := 1159) (by decide) g1_11020403_646) (rings_cat (Hd1_11020403.rows (lo := 1805) (n := 1429) (by decide) g1_11020403_1805) (rings_cat (Hd1_11020403.rows (lo := 3234) (n := 1458) (by decide) g1_11020403_3234) (Hd1_11020403.rows (lo := 4692) (n := 1068) (by decide) g1_11020403_4692))))))
theorem d1_11020403 : Dead 769 451 (fun k => 1 ≤ k) p1_11020403 := dead_of (by decide) (closed_of Hd1_11020403 G1_11020403 (Hd1_11020403.right (by decide) (by decide) r1_11020403)) _ (fun k h => h) hT1
end K8
