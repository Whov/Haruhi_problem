import Cases.Tgt
import Cases.E1_504050400_0
import Cases.E1_504050400_1
import Cases.E1_504050400_2
import Cases.E1_504050400_3
import Cases.E1_504050400_4
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_504050400 : Head 769 451 1 true p1_504050400 PR1_504050400 3230 2340 1613 U1_504050400 231 3570 2327990 14484 := head_ok invOK h1_504050400
theorem G1_504050400 : ∀ r < 5760, RingOK PR1_504050400 3230 2340 U1_504050400 r := rings_all (rings_cat (Hd1_504050400.rows (lo := 0) (n := 368) (by decide) g1_504050400_0) (rings_cat (Hd1_504050400.rows (lo := 368) (n := 297) (by decide) g1_504050400_368) (rings_cat (Hd1_504050400.rows (lo := 665) (n := 1339) (by decide) g1_504050400_665) (rings_cat (Hd1_504050400.rows (lo := 2004) (n := 1493) (by decide) g1_504050400_2004) (rings_cat (Hd1_504050400.rows (lo := 3497) (n := 1542) (by decide) g1_504050400_3497) (Hd1_504050400.rows (lo := 5039) (n := 721) (by decide) g1_504050400_5039))))))
theorem d1_504050400 : Dead 769 451 (fun k => 1 ≤ k) p1_504050400 := dead_of (by decide) (closed_of Hd1_504050400 G1_504050400 (Hd1_504050400.split tr1_504050400 tf1_504050400 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_504050400_0) (List.all_eq_true.mp r1_504050400_1)))) _ (fun k h => h) hT1
end K8
