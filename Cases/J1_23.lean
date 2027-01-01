import Cases.Tgt
import Cases.E1_23_0
import Cases.E1_23_1
import Cases.E1_23_2
import Cases.E1_23_3
import Cases.E1_23_4
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_23 : Head 769 451 1 true p1_23 PR1_23 4000 3042 0 U1_23 639 756 2913000 50043 := head_ok invOK h1_23
theorem G1_23 : ∀ r < 5760, RingOK PR1_23 4000 3042 U1_23 r := rings_all (rings_cat (Hd1_23.rows (lo := 0) (n := 250) (by decide) g1_23_0) (rings_cat (Hd1_23.rows (lo := 250) (n := 310) (by decide) g1_23_250) (rings_cat (Hd1_23.rows (lo := 560) (n := 523) (by decide) g1_23_560) (rings_cat (Hd1_23.rows (lo := 1083) (n := 1163) (by decide) g1_23_1083) (rings_cat (Hd1_23.rows (lo := 2246) (n := 1100) (by decide) g1_23_2246) (rings_cat (Hd1_23.rows (lo := 3346) (n := 1182) (by decide) g1_23_3346) (rings_cat (Hd1_23.rows (lo := 4528) (n := 1022) (by decide) g1_23_4528) (Hd1_23.rows (lo := 5550) (n := 210) (by decide) g1_23_5550))))))))
theorem d1_23 : Dead 769 451 (fun k => 1 ≤ k) p1_23 := dead_of (by decide) (closed_of Hd1_23 G1_23 (Hd1_23.right (by decide) (by decide) r1_23)) _ (fun k h => h) hT1
end K8
