import Cases.Tgt
import Cases.E1_504050102_0
import Cases.E1_504050102_1
import Cases.E1_504050102_2
import Cases.E1_504050102_3
import Cases.E1_504050102_4
import Cases.E1_504050102_5
import Cases.E1_504050102_6
import Cases.E1_504050102_7
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_504050102 : Head 769 451 1 true p1_504050102 PR1_504050102 3230 2419 1499 U1_504050102 682 3142 2327500 14939 := head_ok invOK h1_504050102
theorem G1_504050102 : ∀ r < 5760, RingOK PR1_504050102 3230 2419 U1_504050102 r := rings_all (rings_cat (Hd1_504050102.rows (lo := 0) (n := 289) (by decide) g1_504050102_0) (rings_cat (Hd1_504050102.rows (lo := 289) (n := 254) (by decide) g1_504050102_289) (rings_cat (Hd1_504050102.rows (lo := 543) (n := 689) (by decide) g1_504050102_543) (rings_cat (Hd1_504050102.rows (lo := 1232) (n := 1146) (by decide) g1_504050102_1232) (rings_cat (Hd1_504050102.rows (lo := 2378) (n := 1355) (by decide) g1_504050102_2378) (rings_cat (Hd1_504050102.rows (lo := 3733) (n := 1263) (by decide) g1_504050102_3733) (Hd1_504050102.rows (lo := 4996) (n := 764) (by decide) g1_504050102_4996)))))))
theorem d1_504050102 : Dead 769 451 (fun k => 1 ≤ k) p1_504050102 := dead_of (by decide) (closed_of Hd1_504050102 G1_504050102 (Hd1_504050102.split tr1_504050102 tf1_504050102 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_504050102_0) (fa_cat (List.all_eq_true.mp r1_504050102_1) (fa_cat (List.all_eq_true.mp r1_504050102_2) (fa_cat (List.all_eq_true.mp r1_504050102_3) (fa_cat (List.all_eq_true.mp r1_504050102_4) (fa_cat (List.all_eq_true.mp r1_504050102_5) (List.all_eq_true.mp r1_504050102_6))))))))) _ (fun k h => h) hT1
end K8
