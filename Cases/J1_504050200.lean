import Cases.Tgt
import Cases.E1_504050200_0
import Cases.E1_504050200_1
import Cases.E1_504050200_2
import Cases.E1_504050200_3
import Cases.E1_504050200_4
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_504050200 : Head 769 451 1 true p1_504050200 PR1_504050200 3230 2295 1406 U1_504050200 231 419 2327990 14232 := head_ok invOK h1_504050200
theorem G1_504050200 : ∀ r < 5760, RingOK PR1_504050200 3230 2295 U1_504050200 r := rings_all (rings_cat (Hd1_504050200.rows (lo := 0) (n := 363) (by decide) g1_504050200_0) (rings_cat (Hd1_504050200.rows (lo := 363) (n := 347) (by decide) g1_504050200_363) (rings_cat (Hd1_504050200.rows (lo := 710) (n := 1410) (by decide) g1_504050200_710) (rings_cat (Hd1_504050200.rows (lo := 2120) (n := 1481) (by decide) g1_504050200_2120) (rings_cat (Hd1_504050200.rows (lo := 3601) (n := 1489) (by decide) g1_504050200_3601) (Hd1_504050200.rows (lo := 5090) (n := 670) (by decide) g1_504050200_5090))))))
theorem d1_504050200 : Dead 769 451 (fun k => 1 ≤ k) p1_504050200 := dead_of (by decide) (closed_of Hd1_504050200 G1_504050200 (Hd1_504050200.split tr1_504050200 tf1_504050200 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_504050200_0) (fa_cat (List.all_eq_true.mp r1_504050200_1) (List.all_eq_true.mp r1_504050200_2))))) _ (fun k h => h) hT1
end K8
