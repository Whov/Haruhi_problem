import Cases.Tgt
import Cases.E1_50405030301_0
import Cases.E1_50405030301_1
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_50405030301 : Head 769 451 1 true p1_50405030301 PR1_50405030301 3945 3013 2103 U1_50405030301 580 1412 2739920 105597 := head_ok invOK h1_50405030301
theorem G1_50405030301 : ∀ r < 5760, RingOK PR1_50405030301 3945 3013 U1_50405030301 r := rings_all (rings_cat (Hd1_50405030301.rows (lo := 0) (n := 773) (by decide) g1_50405030301_0) (rings_cat (Hd1_50405030301.rows (lo := 773) (n := 3075) (by decide) g1_50405030301_773) (Hd1_50405030301.rows (lo := 3848) (n := 1912) (by decide) g1_50405030301_3848)))
theorem d1_50405030301 : Dead 769 451 (fun k => 1 ≤ k) p1_50405030301 := dead_of (by decide) (closed_of Hd1_50405030301 G1_50405030301 (Hd1_50405030301.right (by decide) (by decide) r1_50405030301)) _ (fun k h => h) hT1
end K8
