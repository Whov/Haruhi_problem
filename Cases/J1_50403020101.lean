import Cases.Tgt
import Cases.E1_50403020101_0
import Cases.E1_50403020101_1
import Cases.E1_50403020101_2
import Cases.E1_50403020101_3
import Cases.E1_50403020101_4
import Cases.E1_50403020101_5
import Cases.E1_50403020101_6
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_50403020101 : Head 769 451 1 true p1_50403020101 PR1_50403020101 3055 2374 1441 U1_50403020101 580 4569 2196660 6756 := head_ok invOK h1_50403020101
theorem G1_50403020101 : ∀ r < 5760, RingOK PR1_50403020101 3055 2374 U1_50403020101 r := rings_all (rings_cat (Hd1_50403020101.rows (lo := 0) (n := 332) (by decide) g1_50403020101_0) (rings_cat (Hd1_50403020101.rows (lo := 332) (n := 254) (by decide) g1_50403020101_332) (rings_cat (Hd1_50403020101.rows (lo := 586) (n := 812) (by decide) g1_50403020101_586) (rings_cat (Hd1_50403020101.rows (lo := 1398) (n := 1362) (by decide) g1_50403020101_1398) (rings_cat (Hd1_50403020101.rows (lo := 2760) (n := 1407) (by decide) g1_50403020101_2760) (rings_cat (Hd1_50403020101.rows (lo := 4167) (n := 1298) (by decide) g1_50403020101_4167) (Hd1_50403020101.rows (lo := 5465) (n := 295) (by decide) g1_50403020101_5465)))))))
theorem d1_50403020101 : Dead 769 451 (fun k => 1 ≤ k) p1_50403020101 := dead_of (by decide) (closed_of Hd1_50403020101 G1_50403020101 (Hd1_50403020101.split tr1_50403020101 tf1_50403020101 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_50403020101_0) (fa_cat (List.all_eq_true.mp r1_50403020101_1) (fa_cat (List.all_eq_true.mp r1_50403020101_2) (fa_cat (List.all_eq_true.mp r1_50403020101_3) (fa_cat (List.all_eq_true.mp r1_50403020101_4) (fa_cat (List.all_eq_true.mp r1_50403020101_5) (List.all_eq_true.mp r1_50403020101_6))))))))) _ (fun k h => h) hT1
end K8
