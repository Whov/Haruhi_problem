import Cases.Tgt
import Cases.E1_2_0
import Cases.E1_2_1
import Cases.E1_2_2
import Cases.E1_2_3
import Cases.E1_2_4
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_2 : Head 769 451 1 true p1_2 PR1_2 4035 3189 0 U1_2 1090 3370 2936670 52420 := head_ok invOK h1_2
theorem G1_2 : ∀ r < 5760, RingOK PR1_2 4035 3189 U1_2 r := rings_all (rings_cat (Hd1_2.rows (lo := 0) (n := 340) (by decide) g1_2_0) (rings_cat (Hd1_2.rows (lo := 340) (n := 311) (by decide) g1_2_340) (rings_cat (Hd1_2.rows (lo := 651) (n := 1180) (by decide) g1_2_651) (rings_cat (Hd1_2.rows (lo := 1831) (n := 1221) (by decide) g1_2_1831) (rings_cat (Hd1_2.rows (lo := 3052) (n := 1211) (by decide) g1_2_3052) (rings_cat (Hd1_2.rows (lo := 4263) (n := 1288) (by decide) g1_2_4263) (Hd1_2.rows (lo := 5551) (n := 209) (by decide) g1_2_5551)))))))
theorem d1_2 : Dead 769 451 (fun k => 1 ≤ k) p1_2 := dead_of (by decide) (closed_of Hd1_2 G1_2 (Hd1_2.right (by decide) (by decide) r1_2)) _ (fun k h => h) hT1
end K8
