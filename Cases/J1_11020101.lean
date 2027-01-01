import Cases.Tgt
import Cases.E1_11020101_0
import Cases.E1_11020101_1
import Cases.E1_11020101_2
import Cases.E1_11020101_3
import Cases.E1_11020101_4
import Cases.E1_11020101_5
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_11020101 : Head 769 451 1 true p1_11020101 PR1_11020101 3160 2320 0 U1_11020101 784 421 2292480 10321 := head_ok invOK h1_11020101
theorem G1_11020101 : ∀ r < 5760, RingOK PR1_11020101 3160 2320 U1_11020101 r := rings_all (rings_cat (Hd1_11020101.rows (lo := 0) (n := 194) (by decide) g1_11020101_0) (rings_cat (Hd1_11020101.rows (lo := 194) (n := 258) (by decide) g1_11020101_194) (rings_cat (Hd1_11020101.rows (lo := 452) (n := 253) (by decide) g1_11020101_452) (rings_cat (Hd1_11020101.rows (lo := 705) (n := 998) (by decide) g1_11020101_705) (rings_cat (Hd1_11020101.rows (lo := 1703) (n := 1067) (by decide) g1_11020101_1703) (rings_cat (Hd1_11020101.rows (lo := 2770) (n := 1089) (by decide) g1_11020101_2770) (rings_cat (Hd1_11020101.rows (lo := 3859) (n := 980) (by decide) g1_11020101_3859) (Hd1_11020101.rows (lo := 4839) (n := 921) (by decide) g1_11020101_4839))))))))
theorem d1_11020101 : Dead 769 451 (fun k => 1 ≤ k) p1_11020101 := dead_of (by decide) (closed_of Hd1_11020101 G1_11020101 (Hd1_11020101.right (by decide) (by decide) r1_11020101)) _ (fun k h => h) hT1
end K8
