import Cases.Tgt
import Cases.E1_11020404_0
import Cases.E1_11020404_1
import Cases.E1_11020404_2
import Cases.E1_11020404_3
import Cases.E1_11020404_4
import Cases.E1_11020404_5
import Cases.E1_11020404_6
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_11020404 : Head 769 451 1 true p1_11020404 PR1_11020404 3230 2385 0 U1_11020404 784 4039 2340240 13586 := head_ok invOK h1_11020404
theorem G1_11020404 : ∀ r < 5760, RingOK PR1_11020404 3230 2385 U1_11020404 r := rings_all (rings_cat (Hd1_11020404.rows (lo := 0) (n := 173) (by decide) g1_11020404_0) (rings_cat (Hd1_11020404.rows (lo := 173) (n := 223) (by decide) g1_11020404_173) (rings_cat (Hd1_11020404.rows (lo := 396) (n := 252) (by decide) g1_11020404_396) (rings_cat (Hd1_11020404.rows (lo := 648) (n := 658) (by decide) g1_11020404_648) (rings_cat (Hd1_11020404.rows (lo := 1306) (n := 1147) (by decide) g1_11020404_1306) (rings_cat (Hd1_11020404.rows (lo := 2453) (n := 938) (by decide) g1_11020404_2453) (rings_cat (Hd1_11020404.rows (lo := 3391) (n := 908) (by decide) g1_11020404_3391) (rings_cat (Hd1_11020404.rows (lo := 4299) (n := 950) (by decide) g1_11020404_4299) (Hd1_11020404.rows (lo := 5249) (n := 511) (by decide) g1_11020404_5249)))))))))
theorem d1_11020404 : Dead 769 451 (fun k => 1 ≤ k) p1_11020404 := dead_of (by decide) (closed_of Hd1_11020404 G1_11020404 (Hd1_11020404.right (by decide) (by decide) r1_11020404)) _ (fun k h => h) hT1
end K8
