import Cases.Tgt
import Cases.E1_50403020100_0
import Cases.E1_50403020100_1
import Cases.E1_50403020100_2
import Cases.E1_50403020100_3
import Cases.E1_50403020100_4
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_50403020100 : Head 769 451 1 true p1_50403020100 PR1_50403020100 3910 3623 3570 U1_50403020100 580 4228 2692680 129714 := head_ok invOK h1_50403020100
theorem G1_50403020100 : ∀ r < 5760, RingOK PR1_50403020100 3910 3623 U1_50403020100 r := rings_all (rings_cat (Hd1_50403020100.rows (lo := 0) (n := 278) (by decide) g1_50403020100_0) (rings_cat (Hd1_50403020100.rows (lo := 278) (n := 154) (by decide) g1_50403020100_278) (rings_cat (Hd1_50403020100.rows (lo := 432) (n := 228) (by decide) g1_50403020100_432) (rings_cat (Hd1_50403020100.rows (lo := 660) (n := 2239) (by decide) g1_50403020100_660) (Hd1_50403020100.rows (lo := 2899) (n := 2861) (by decide) g1_50403020100_2899)))))
theorem d1_50403020100 : Dead 769 451 (fun k => 1 ≤ k) p1_50403020100 := dead_of (by decide) (closed_of Hd1_50403020100 G1_50403020100 (Hd1_50403020100.split tr1_50403020100 tf1_50403020100 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_50403020100_0) (fa_cat (List.all_eq_true.mp r1_50403020100_1) (fa_cat (List.all_eq_true.mp r1_50403020100_2) (List.all_eq_true.mp r1_50403020100_3)))))) _ (fun k h => h) hT1
end K8
