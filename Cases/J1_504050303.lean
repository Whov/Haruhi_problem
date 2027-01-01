import Cases.Tgt
import Cases.E1_504050303_0
import Cases.E1_504050303_1
import Cases.E1_504050303_2
import Cases.E1_504050303_3
import Cases.E1_504050303_4
import Cases.E1_504050303_5
import Cases.E1_504050303_6
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_504050303 : Head 769 451 1 true p1_504050303 PR1_504050303 3945 3259 1801 U1_504050303 231 384 2779335 81906 := head_ok invOK h1_504050303
theorem G1_504050303 : ∀ r < 5760, RingOK PR1_504050303 3945 3259 U1_504050303 r := rings_all (rings_cat (Hd1_504050303.rows (lo := 0) (n := 635) (by decide) g1_504050303_0) (rings_cat (Hd1_504050303.rows (lo := 635) (n := 2844) (by decide) g1_504050303_635) (Hd1_504050303.rows (lo := 3479) (n := 2281) (by decide) g1_504050303_3479)))
theorem d1_504050303 : Dead 769 451 (fun k => 1 ≤ k) p1_504050303 := dead_of (by decide) (closed_of Hd1_504050303 G1_504050303 (Hd1_504050303.split tr1_504050303 tf1_504050303 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_504050303_0) (fa_cat (List.all_eq_true.mp r1_504050303_1) (fa_cat (List.all_eq_true.mp r1_504050303_2) (fa_cat (List.all_eq_true.mp r1_504050303_3) (fa_cat (List.all_eq_true.mp r1_504050303_4) (fa_cat (List.all_eq_true.mp r1_504050303_5) (fa_cat (List.all_eq_true.mp r1_504050303_6) (fa_cat (List.all_eq_true.mp r1_504050303_7) (fa_cat (List.all_eq_true.mp r1_504050303_8) (fa_cat (List.all_eq_true.mp r1_504050303_9) (List.all_eq_true.mp r1_504050303_10))))))))))))) _ (fun k h => h) hT1
end K8
