import Cases.Tgt
import Cases.E1_11020300_0
import Cases.E1_11020300_1
import Cases.E1_11020300_2
import Cases.E1_11020300_3
import Cases.E1_11020300_4
import Cases.E1_11020300_5
import Cases.E1_11020300_6
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_11020300 : Head 769 451 1 true p1_11020300 PR1_11020300 3230 2475 0 U1_11020300 784 3704 2340240 13676 := head_ok invOK h1_11020300
theorem G1_11020300 : ∀ r < 5760, RingOK PR1_11020300 3230 2475 U1_11020300 r := rings_all (rings_cat (Hd1_11020300.rows (lo := 0) (n := 153) (by decide) g1_11020300_0) (rings_cat (Hd1_11020300.rows (lo := 153) (n := 175) (by decide) g1_11020300_153) (rings_cat (Hd1_11020300.rows (lo := 328) (n := 227) (by decide) g1_11020300_328) (rings_cat (Hd1_11020300.rows (lo := 555) (n := 308) (by decide) g1_11020300_555) (rings_cat (Hd1_11020300.rows (lo := 863) (n := 989) (by decide) g1_11020300_863) (rings_cat (Hd1_11020300.rows (lo := 1852) (n := 974) (by decide) g1_11020300_1852) (rings_cat (Hd1_11020300.rows (lo := 2826) (n := 1004) (by decide) g1_11020300_2826) (rings_cat (Hd1_11020300.rows (lo := 3830) (n := 1115) (by decide) g1_11020300_3830) (Hd1_11020300.rows (lo := 4945) (n := 815) (by decide) g1_11020300_4945)))))))))
theorem d1_11020300 : Dead 769 451 (fun k => 1 ≤ k) p1_11020300 := dead_of (by decide) (closed_of Hd1_11020300 G1_11020300 (Hd1_11020300.right (by decide) (by decide) r1_11020300)) _ (fun k h => h) hT1
end K8
