import Cases.Tgt
import Cases.E1_11020200_0
import Cases.E1_11020200_1
import Cases.E1_11020200_2
import Cases.E1_11020200_3
import Cases.E1_11020200_4
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_11020200 : Head 769 451 1 true p1_11020200 PR1_11020200 3230 2492 61 U1_11020200 333 3808 2340730 13264 := head_ok invOK h1_11020200
theorem G1_11020200 : ∀ r < 5760, RingOK PR1_11020200 3230 2492 U1_11020200 r := rings_all (rings_cat (Hd1_11020200.rows (lo := 0) (n := 301) (by decide) g1_11020200_0) (rings_cat (Hd1_11020200.rows (lo := 301) (n := 387) (by decide) g1_11020200_301) (rings_cat (Hd1_11020200.rows (lo := 688) (n := 1160) (by decide) g1_11020200_688) (rings_cat (Hd1_11020200.rows (lo := 1848) (n := 1426) (by decide) g1_11020200_1848) (rings_cat (Hd1_11020200.rows (lo := 3274) (n := 1354) (by decide) g1_11020200_3274) (Hd1_11020200.rows (lo := 4628) (n := 1132) (by decide) g1_11020200_4628))))))
theorem d1_11020200 : Dead 769 451 (fun k => 1 ≤ k) p1_11020200 := dead_of (by decide) (closed_of Hd1_11020200 G1_11020200 (Hd1_11020200.right (by decide) (by decide) r1_11020200)) _ (fun k h => h) hT1
end K8
