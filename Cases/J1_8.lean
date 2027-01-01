import Cases.Tgt
import Cases.E1_8_0
import Cases.E1_8_1
import Cases.E1_8_2
import Cases.E1_8_3
import Cases.E1_8_4
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_8 : Head 769 451 1 true p1_8 PR1_8 3650 2726 121 U1_8 1090 301 2669700 34148 := head_ok invOK h1_8
theorem G1_8 : ∀ r < 5760, RingOK PR1_8 3650 2726 U1_8 r := rings_all (rings_cat (Hd1_8.rows (lo := 0) (n := 317) (by decide) g1_8_0) (rings_cat (Hd1_8.rows (lo := 317) (n := 320) (by decide) g1_8_317) (rings_cat (Hd1_8.rows (lo := 637) (n := 836) (by decide) g1_8_637) (rings_cat (Hd1_8.rows (lo := 1473) (n := 1096) (by decide) g1_8_1473) (rings_cat (Hd1_8.rows (lo := 2569) (n := 1069) (by decide) g1_8_2569) (rings_cat (Hd1_8.rows (lo := 3638) (n := 1219) (by decide) g1_8_3638) (Hd1_8.rows (lo := 4857) (n := 903) (by decide) g1_8_4857)))))))
theorem d1_8 : Dead 769 451 (fun k => 1 ≤ k) p1_8 := dead_of (by decide) (closed_of Hd1_8 G1_8 (Hd1_8.right (by decide) (by decide) r1_8)) _ (fun k h => h) hT1
end K8
