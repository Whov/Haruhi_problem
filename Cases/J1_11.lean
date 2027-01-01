import Cases.Tgt
import Cases.E1_11_0
import Cases.E1_11_1
import Cases.E1_11_2
import Cases.E1_11_3
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_11 : Head 769 451 1 true p1_11 PR1_11 3945 2996 0 U1_11 188 4215 2840760 81537 := head_ok invOK h1_11
theorem G1_11 : ∀ r < 5760, RingOK PR1_11 3945 2996 U1_11 r := rings_all (rings_cat (Hd1_11.rows (lo := 0) (n := 383) (by decide) g1_11_0) (rings_cat (Hd1_11.rows (lo := 383) (n := 430) (by decide) g1_11_383) (rings_cat (Hd1_11.rows (lo := 813) (n := 1718) (by decide) g1_11_813) (rings_cat (Hd1_11.rows (lo := 2531) (n := 1594) (by decide) g1_11_2531) (rings_cat (Hd1_11.rows (lo := 4125) (n := 1525) (by decide) g1_11_4125) (Hd1_11.rows (lo := 5650) (n := 110) (by decide) g1_11_5650))))))
theorem d1_11 : Dead 769 451 (fun k => 1 ≤ k) p1_11 := dead_of (by decide) (closed_of Hd1_11 G1_11 (Hd1_11.right (by decide) (by decide) r1_11)) _ (fun k h => h) hT1
end K8
