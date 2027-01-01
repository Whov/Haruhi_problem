import Cases.Tgt
import Cases.E1_15_0
import Cases.E1_15_1
import Cases.E1_15_2
import Cases.E1_15_3
import Cases.E1_15_4
import Cases.E1_15_5
import Cases.E1_15_6
import Cases.E1_15_7
import Cases.E1_15_8
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_15 : Head 769 451 1 true p1_15 PR1_15 3440 2569 0 U1_15 188 1111 2525120 23050 := head_ok invOK h1_15
theorem G1_15 : ∀ r < 5760, RingOK PR1_15 3440 2569 U1_15 r := rings_all (rings_cat (Hd1_15.rows (lo := 0) (n := 161) (by decide) g1_15_0) (rings_cat (Hd1_15.rows (lo := 161) (n := 115) (by decide) g1_15_161) (rings_cat (Hd1_15.rows (lo := 276) (n := 161) (by decide) g1_15_276) (rings_cat (Hd1_15.rows (lo := 437) (n := 174) (by decide) g1_15_437) (rings_cat (Hd1_15.rows (lo := 611) (n := 317) (by decide) g1_15_611) (rings_cat (Hd1_15.rows (lo := 928) (n := 763) (by decide) g1_15_928) (rings_cat (Hd1_15.rows (lo := 1691) (n := 680) (by decide) g1_15_1691) (rings_cat (Hd1_15.rows (lo := 2371) (n := 764) (by decide) g1_15_2371) (rings_cat (Hd1_15.rows (lo := 3135) (n := 613) (by decide) g1_15_3135) (rings_cat (Hd1_15.rows (lo := 3748) (n := 669) (by decide) g1_15_3748) (rings_cat (Hd1_15.rows (lo := 4417) (n := 751) (by decide) g1_15_4417) (Hd1_15.rows (lo := 5168) (n := 592) (by decide) g1_15_5168))))))))))))
theorem d1_15 : Dead 769 451 (fun k => 1 ≤ k) p1_15 := dead_of (by decide) (closed_of Hd1_15 G1_15 (Hd1_15.right (by decide) (by decide) r1_15)) _ (fun k h => h) hT1
end K8
