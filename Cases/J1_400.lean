import Cases.Tgt
import Cases.E1_400_0
import Cases.E1_400_1
import Cases.E1_400_2
import Cases.E1_400_3
import Cases.E1_400_4
import Cases.E1_400_5
import Cases.E1_400_6
import Cases.E1_400_7
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_400 : Head 769 451 1 true p1_400 PR1_400 3230 2496 1381 U1_400 86 2198 2366700 14458 := head_ok invOK h1_400
theorem G1_400 : ∀ r < 5760, RingOK PR1_400 3230 2496 U1_400 r := rings_all (rings_cat (Hd1_400.rows (lo := 0) (n := 248) (by decide) g1_400_0) (rings_cat (Hd1_400.rows (lo := 248) (n := 247) (by decide) g1_400_248) (rings_cat (Hd1_400.rows (lo := 495) (n := 329) (by decide) g1_400_495) (rings_cat (Hd1_400.rows (lo := 824) (n := 826) (by decide) g1_400_824) (rings_cat (Hd1_400.rows (lo := 1650) (n := 890) (by decide) g1_400_1650) (rings_cat (Hd1_400.rows (lo := 2540) (n := 1054) (by decide) g1_400_2540) (rings_cat (Hd1_400.rows (lo := 3594) (n := 1098) (by decide) g1_400_3594) (rings_cat (Hd1_400.rows (lo := 4692) (n := 960) (by decide) g1_400_4692) (Hd1_400.rows (lo := 5652) (n := 108) (by decide) g1_400_5652)))))))))
theorem d1_400 : Dead 769 451 (fun k => 1 ≤ k) p1_400 := dead_of (by decide) (closed_of Hd1_400 G1_400 (Hd1_400.split tr1_400 tf1_400 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_400_0) (fa_cat (List.all_eq_true.mp r1_400_1) (fa_cat (List.all_eq_true.mp r1_400_2) (fa_cat (List.all_eq_true.mp r1_400_3) (List.all_eq_true.mp r1_400_4))))))) _ (fun k h => h) hT1
end K8
