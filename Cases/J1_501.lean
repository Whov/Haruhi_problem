import Cases.Tgt
import Cases.E1_501_0
import Cases.E1_501_1
import Cases.E1_501_2
import Cases.E1_501_3
import Cases.E1_501_4
import Cases.E1_501_5
import Cases.E1_501_6
import Cases.E1_501_7
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_501 : Head 769 451 1 true p1_501 PR1_501 3650 2997 1764 U1_501 988 4887 2655400 35762 := head_ok invOK h1_501
theorem G1_501 : ∀ r < 5760, RingOK PR1_501 3650 2997 U1_501 r := rings_all (rings_cat (Hd1_501.rows (lo := 0) (n := 354) (by decide) g1_501_0) (rings_cat (Hd1_501.rows (lo := 354) (n := 317) (by decide) g1_501_354) (rings_cat (Hd1_501.rows (lo := 671) (n := 1215) (by decide) g1_501_671) (rings_cat (Hd1_501.rows (lo := 1886) (n := 1397) (by decide) g1_501_1886) (rings_cat (Hd1_501.rows (lo := 3283) (n := 1452) (by decide) g1_501_3283) (Hd1_501.rows (lo := 4735) (n := 1025) (by decide) g1_501_4735))))))
theorem d1_501 : Dead 769 451 (fun k => 1 ≤ k) p1_501 := dead_of (by decide) (closed_of Hd1_501 G1_501 (Hd1_501.split tr1_501 tf1_501 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_501_0) (fa_cat (List.all_eq_true.mp r1_501_1) (fa_cat (List.all_eq_true.mp r1_501_2) (fa_cat (List.all_eq_true.mp r1_501_3) (fa_cat (List.all_eq_true.mp r1_501_4) (fa_cat (List.all_eq_true.mp r1_501_5) (fa_cat (List.all_eq_true.mp r1_501_6) (fa_cat (List.all_eq_true.mp r1_501_7) (List.all_eq_true.mp r1_501_8))))))))))) _ (fun k h => h) hT1
end K8
