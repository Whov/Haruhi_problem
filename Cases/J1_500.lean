import Cases.Tgt
import Cases.E1_500_0
import Cases.E1_500_1
import Cases.E1_500_2
import Cases.E1_500_3
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_500 : Head 769 451 1 true p1_500 PR1_500 3945 2862 1501 U1_500 86 4892 2825550 82334 := head_ok invOK h1_500
theorem G1_500 : ∀ r < 5760, RingOK PR1_500 3945 2862 U1_500 r := rings_all (rings_cat (Hd1_500.rows (lo := 0) (n := 479) (by decide) g1_500_0) (rings_cat (Hd1_500.rows (lo := 479) (n := 1176) (by decide) g1_500_479) (rings_cat (Hd1_500.rows (lo := 1655) (n := 1769) (by decide) g1_500_1655) (rings_cat (Hd1_500.rows (lo := 3424) (n := 1860) (by decide) g1_500_3424) (Hd1_500.rows (lo := 5284) (n := 476) (by decide) g1_500_5284)))))
theorem d1_500 : Dead 769 451 (fun k => 1 ≤ k) p1_500 := dead_of (by decide) (closed_of Hd1_500 G1_500 (Hd1_500.right (by decide) (by decide) r1_500)) _ (fun k h => h) hT1
end K8
