import Cases.Tgt
import Cases.E1_5040102020100_0
import Cases.E1_5040102020100_1
import Cases.E1_5040102020100_2
import Cases.E1_5040102020100_3
import Cases.E1_5040102020100_4
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_5040102020100 : Head 769 451 1 true p1_5040102020100 PR1_5040102020100 3880 2922 2253 U1_5040102020100 478 323 2630880 152376 := head_ok invOK h1_5040102020100
theorem G1_5040102020100 : ∀ r < 5760, RingOK PR1_5040102020100 3880 2922 U1_5040102020100 r := rings_all (rings_cat (Hd1_5040102020100.rows (lo := 0) (n := 636) (by decide) g1_5040102020100_0) (rings_cat (Hd1_5040102020100.rows (lo := 636) (n := 3809) (by decide) g1_5040102020100_636) (Hd1_5040102020100.rows (lo := 4445) (n := 1315) (by decide) g1_5040102020100_4445)))
theorem d1_5040102020100 : Dead 769 451 (fun k => 1 ≤ k) p1_5040102020100 := dead_of (by decide) (closed_of Hd1_5040102020100 G1_5040102020100 (Hd1_5040102020100.split tr1_5040102020100 tf1_5040102020100 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_5040102020100_0) (fa_cat (List.all_eq_true.mp r1_5040102020100_1) (fa_cat (List.all_eq_true.mp r1_5040102020100_2) (fa_cat (List.all_eq_true.mp r1_5040102020100_3) (fa_cat (List.all_eq_true.mp r1_5040102020100_4) (fa_cat (List.all_eq_true.mp r1_5040102020100_5) (fa_cat (List.all_eq_true.mp r1_5040102020100_6) (List.all_eq_true.mp r1_5040102020100_7)))))))))) _ (fun k h => h) hT1
end K8
