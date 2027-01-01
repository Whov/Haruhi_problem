import Cases.Tgt
import Cases.E1_5040102020102_0
import Cases.E1_5040102020102_1
import Cases.E1_5040102020102_2
import Cases.E1_5040102020102_3
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_5040102020102 : Head 769 451 1 true p1_5040102020102 PR1_5040102020102 3945 3189 2521 U1_5040102020102 478 302 2724840 105491 := head_ok invOK h1_5040102020102
theorem G1_5040102020102 : ∀ r < 5760, RingOK PR1_5040102020102 3945 3189 U1_5040102020102 r := rings_all (rings_cat (Hd1_5040102020102.rows (lo := 0) (n := 1525) (by decide) g1_5040102020102_0) (Hd1_5040102020102.rows (lo := 1525) (n := 4235) (by decide) g1_5040102020102_1525))
theorem d1_5040102020102 : Dead 769 451 (fun k => 1 ≤ k) p1_5040102020102 := dead_of (by decide) (closed_of Hd1_5040102020102 G1_5040102020102 (Hd1_5040102020102.split tr1_5040102020102 tf1_5040102020102 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_5040102020102_0) (fa_cat (List.all_eq_true.mp r1_5040102020102_1) (fa_cat (List.all_eq_true.mp r1_5040102020102_2) (fa_cat (List.all_eq_true.mp r1_5040102020102_3) (fa_cat (List.all_eq_true.mp r1_5040102020102_4) (List.all_eq_true.mp r1_5040102020102_5)))))))) _ (fun k h => h) hT1
end K8
