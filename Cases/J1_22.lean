import Cases.Tgt
import Cases.E1_22_0
import Cases.E1_22_1
import Cases.E1_22_2
import Cases.E1_22_3
import Cases.E1_22_4
import Cases.E1_22_5
import Cases.E1_22_6
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_22 : Head 769 451 1 true p1_22 PR1_22 3650 2937 0 U1_22 188 4060 2670800 33138 := head_ok invOK h1_22
theorem G1_22 : ∀ r < 5760, RingOK PR1_22 3650 2937 U1_22 r := rings_all (rings_cat (Hd1_22.rows (lo := 0) (n := 186) (by decide) g1_22_0) (rings_cat (Hd1_22.rows (lo := 186) (n := 192) (by decide) g1_22_186) (rings_cat (Hd1_22.rows (lo := 378) (n := 222) (by decide) g1_22_378) (rings_cat (Hd1_22.rows (lo := 600) (n := 399) (by decide) g1_22_600) (rings_cat (Hd1_22.rows (lo := 999) (n := 817) (by decide) g1_22_999) (rings_cat (Hd1_22.rows (lo := 1816) (n := 962) (by decide) g1_22_1816) (rings_cat (Hd1_22.rows (lo := 2778) (n := 788) (by decide) g1_22_2778) (rings_cat (Hd1_22.rows (lo := 3566) (n := 823) (by decide) g1_22_3566) (rings_cat (Hd1_22.rows (lo := 4389) (n := 963) (by decide) g1_22_4389) (Hd1_22.rows (lo := 5352) (n := 408) (by decide) g1_22_5352))))))))))
theorem d1_22 : Dead 769 451 (fun k => 1 ≤ k) p1_22 := dead_of (by decide) (closed_of Hd1_22 G1_22 (Hd1_22.right (by decide) (by decide) r1_22)) _ (fun k h => h) hT1
end K8
