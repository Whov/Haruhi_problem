import Cases.Tgt
import Cases.E1_13_0
import Cases.E1_13_1
import Cases.E1_13_2
import Cases.E1_13_3
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_13 : Head 769 451 1 true p1_13 PR1_13 3945 3287 0 U1_13 188 1967 2840760 81828 := head_ok invOK h1_13
theorem G1_13 : ∀ r < 5760, RingOK PR1_13 3945 3287 U1_13 r := rings_all (rings_cat (Hd1_13.rows (lo := 0) (n := 346) (by decide) g1_13_0) (rings_cat (Hd1_13.rows (lo := 346) (n := 555) (by decide) g1_13_346) (rings_cat (Hd1_13.rows (lo := 901) (n := 1323) (by decide) g1_13_901) (rings_cat (Hd1_13.rows (lo := 2224) (n := 1461) (by decide) g1_13_2224) (rings_cat (Hd1_13.rows (lo := 3685) (n := 1640) (by decide) g1_13_3685) (Hd1_13.rows (lo := 5325) (n := 435) (by decide) g1_13_5325))))))
theorem d1_13 : Dead 769 451 (fun k => 1 ≤ k) p1_13 := dead_of (by decide) (closed_of Hd1_13 G1_13 (Hd1_13.right (by decide) (by decide) r1_13)) _ (fun k h => h) hT1
end K8
