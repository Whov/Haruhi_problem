import Cases.Tgt
import Cases.E1_402010200_0
import Cases.E1_402010200_1
import Cases.E1_402010200_2
import Cases.E1_402010200_3
import Cases.E1_402010200_4
import Cases.E1_402010200_5
import Cases.E1_402010200_6
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_402010200 : Head 769 451 1 true p1_402010200 PR1_402010200 3230 2464 1708 U1_402010200 682 150 2327500 15193 := head_ok invOK h1_402010200
theorem G1_402010200 : ∀ r < 5760, RingOK PR1_402010200 3230 2464 U1_402010200 r := rings_all (rings_cat (Hd1_402010200.rows (lo := 0) (n := 262) (by decide) g1_402010200_0) (rings_cat (Hd1_402010200.rows (lo := 262) (n := 279) (by decide) g1_402010200_262) (rings_cat (Hd1_402010200.rows (lo := 541) (n := 662) (by decide) g1_402010200_541) (rings_cat (Hd1_402010200.rows (lo := 1203) (n := 1094) (by decide) g1_402010200_1203) (rings_cat (Hd1_402010200.rows (lo := 2297) (n := 1497) (by decide) g1_402010200_2297) (rings_cat (Hd1_402010200.rows (lo := 3794) (n := 1360) (by decide) g1_402010200_3794) (Hd1_402010200.rows (lo := 5154) (n := 606) (by decide) g1_402010200_5154)))))))
theorem d1_402010200 : Dead 769 451 (fun k => 1 ≤ k) p1_402010200 := dead_of (by decide) (closed_of Hd1_402010200 G1_402010200 (Hd1_402010200.split tr1_402010200 tf1_402010200 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_402010200_0) (fa_cat (List.all_eq_true.mp r1_402010200_1) (fa_cat (List.all_eq_true.mp r1_402010200_2) (fa_cat (List.all_eq_true.mp r1_402010200_3) (List.all_eq_true.mp r1_402010200_4))))))) _ (fun k h => h) hT1
end K8
