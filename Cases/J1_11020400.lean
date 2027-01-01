import Cases.Tgt
import Cases.E1_11020400_0
import Cases.E1_11020400_1
import Cases.E1_11020400_2
import Cases.E1_11020400_3
import Cases.E1_11020400_4
import Cases.E1_11020400_5
import Cases.E1_11020400_6
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_11020400 : Head 769 451 1 true p1_11020400 PR1_11020400 3055 2356 0 U1_11020400 784 946 2220840 5557 := head_ok invOK h1_11020400
theorem G1_11020400 : ∀ r < 5760, RingOK PR1_11020400 3055 2356 U1_11020400 r := rings_all (rings_cat (Hd1_11020400.rows (lo := 0) (n := 163) (by decide) g1_11020400_0) (rings_cat (Hd1_11020400.rows (lo := 163) (n := 179) (by decide) g1_11020400_163) (rings_cat (Hd1_11020400.rows (lo := 342) (n := 270) (by decide) g1_11020400_342) (rings_cat (Hd1_11020400.rows (lo := 612) (n := 557) (by decide) g1_11020400_612) (rings_cat (Hd1_11020400.rows (lo := 1169) (n := 953) (by decide) g1_11020400_1169) (rings_cat (Hd1_11020400.rows (lo := 2122) (n := 1091) (by decide) g1_11020400_2122) (rings_cat (Hd1_11020400.rows (lo := 3213) (n := 974) (by decide) g1_11020400_3213) (rings_cat (Hd1_11020400.rows (lo := 4187) (n := 1002) (by decide) g1_11020400_4187) (Hd1_11020400.rows (lo := 5189) (n := 571) (by decide) g1_11020400_5189)))))))))
theorem d1_11020400 : Dead 769 451 (fun k => 1 ≤ k) p1_11020400 := dead_of (by decide) (closed_of Hd1_11020400 G1_11020400 (Hd1_11020400.right (by decide) (by decide) r1_11020400)) _ (fun k h => h) hT1
end K8
