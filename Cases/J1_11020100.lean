import Cases.Tgt
import Cases.E1_11020100_0
import Cases.E1_11020100_1
import Cases.E1_11020100_2
import Cases.E1_11020100_3
import Cases.E1_11020100_4
import Cases.E1_11020100_5
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_11020100 : Head 769 451 1 true p1_11020100 PR1_11020100 3160 2340 0 U1_11020100 784 1925 2292480 10341 := head_ok invOK h1_11020100
theorem G1_11020100 : ∀ r < 5760, RingOK PR1_11020100 3160 2340 U1_11020100 r := rings_all (rings_cat (Hd1_11020100.rows (lo := 0) (n := 246) (by decide) g1_11020100_0) (rings_cat (Hd1_11020100.rows (lo := 246) (n := 276) (by decide) g1_11020100_246) (rings_cat (Hd1_11020100.rows (lo := 522) (n := 576) (by decide) g1_11020100_522) (rings_cat (Hd1_11020100.rows (lo := 1098) (n := 1110) (by decide) g1_11020100_1098) (rings_cat (Hd1_11020100.rows (lo := 2208) (n := 1209) (by decide) g1_11020100_2208) (rings_cat (Hd1_11020100.rows (lo := 3417) (n := 1135) (by decide) g1_11020100_3417) (rings_cat (Hd1_11020100.rows (lo := 4552) (n := 1034) (by decide) g1_11020100_4552) (Hd1_11020100.rows (lo := 5586) (n := 174) (by decide) g1_11020100_5586))))))))
theorem d1_11020100 : Dead 769 451 (fun k => 1 ≤ k) p1_11020100 := dead_of (by decide) (closed_of Hd1_11020100 G1_11020100 (Hd1_11020100.right (by decide) (by decide) r1_11020100)) _ (fun k h => h) hT1
end K8
