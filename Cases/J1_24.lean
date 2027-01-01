import Cases.Tgt
import Cases.E1_24_0
import Cases.E1_24_1
import Cases.E1_24_2
import Cases.E1_24_3
import Cases.E1_24_4
import Cases.E1_24_5
import Cases.E1_24_6
import Cases.E1_24_7
import Cases.E1_24_8
import Cases.E1_24_9
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_24 : Head 769 451 1 true p1_24 PR1_24 3440 2573 0 U1_24 188 2540 2525120 23054 := head_ok invOK h1_24
theorem G1_24 : ∀ r < 5760, RingOK PR1_24 3440 2573 U1_24 r := rings_all (rings_cat (Hd1_24.rows (lo := 0) (n := 125) (by decide) g1_24_0) (rings_cat (Hd1_24.rows (lo := 125) (n := 120) (by decide) g1_24_125) (rings_cat (Hd1_24.rows (lo := 245) (n := 143) (by decide) g1_24_245) (rings_cat (Hd1_24.rows (lo := 388) (n := 140) (by decide) g1_24_388) (rings_cat (Hd1_24.rows (lo := 528) (n := 131) (by decide) g1_24_528) (rings_cat (Hd1_24.rows (lo := 659) (n := 379) (by decide) g1_24_659) (rings_cat (Hd1_24.rows (lo := 1038) (n := 680) (by decide) g1_24_1038) (rings_cat (Hd1_24.rows (lo := 1718) (n := 552) (by decide) g1_24_1718) (rings_cat (Hd1_24.rows (lo := 2270) (n := 665) (by decide) g1_24_2270) (rings_cat (Hd1_24.rows (lo := 2935) (n := 737) (by decide) g1_24_2935) (rings_cat (Hd1_24.rows (lo := 3672) (n := 723) (by decide) g1_24_3672) (rings_cat (Hd1_24.rows (lo := 4395) (n := 541) (by decide) g1_24_4395) (rings_cat (Hd1_24.rows (lo := 4936) (n := 679) (by decide) g1_24_4936) (Hd1_24.rows (lo := 5615) (n := 145) (by decide) g1_24_5615))))))))))))))
theorem d1_24 : Dead 769 451 (fun k => 1 ≤ k) p1_24 := dead_of (by decide) (closed_of Hd1_24 G1_24 (Hd1_24.split tr1_24 tf1_24 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_24_0) (List.all_eq_true.mp r1_24_1)))) _ (fun k h => h) hT1
end K8
