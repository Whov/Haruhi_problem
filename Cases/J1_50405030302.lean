import Cases.Tgt
import Cases.E1_50405030302_0
import Cases.E1_50405030302_1
import Cases.E1_50405030302_2
import Cases.E1_50405030302_3
import Cases.E1_50405030302_4
import Cases.E1_50405030302_5
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_50405030302 : Head 769 451 1 true p1_50405030302 PR1_50405030302 3055 2358 1321 U1_50405030302 580 3574 2196660 6620 := head_ok invOK h1_50405030302
theorem G1_50405030302 : ∀ r < 5760, RingOK PR1_50405030302 3055 2358 U1_50405030302 r := rings_all (rings_cat (Hd1_50405030302.rows (lo := 0) (n := 342) (by decide) g1_50405030302_0) (rings_cat (Hd1_50405030302.rows (lo := 342) (n := 344) (by decide) g1_50405030302_342) (rings_cat (Hd1_50405030302.rows (lo := 686) (n := 1231) (by decide) g1_50405030302_686) (rings_cat (Hd1_50405030302.rows (lo := 1917) (n := 1459) (by decide) g1_50405030302_1917) (rings_cat (Hd1_50405030302.rows (lo := 3376) (n := 1498) (by decide) g1_50405030302_3376) (Hd1_50405030302.rows (lo := 4874) (n := 886) (by decide) g1_50405030302_4874))))))
theorem d1_50405030302 : Dead 769 451 (fun k => 1 ≤ k) p1_50405030302 := dead_of (by decide) (closed_of Hd1_50405030302 G1_50405030302 (Hd1_50405030302.split tr1_50405030302 tf1_50405030302 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_50405030302_0) (fa_cat (List.all_eq_true.mp r1_50405030302_1) (fa_cat (List.all_eq_true.mp r1_50405030302_2) (fa_cat (List.all_eq_true.mp r1_50405030302_3) (List.all_eq_true.mp r1_50405030302_4))))))) _ (fun k h => h) hT1
end K8
