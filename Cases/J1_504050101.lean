import Cases.Tgt
import Cases.E1_504050101_0
import Cases.E1_504050101_1
import Cases.E1_504050101_2
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_504050101 : Head 769 451 1 true p1_504050101 PR1_504050101 4000 3110 2401 U1_504050101 231 63 2850600 50912 := head_ok invOK h1_504050101
theorem G1_504050101 : ∀ r < 5760, RingOK PR1_504050101 4000 3110 U1_504050101 r := rings_all (rings_cat (Hd1_504050101.rows (lo := 0) (n := 582) (by decide) g1_504050101_0) (rings_cat (Hd1_504050101.rows (lo := 582) (n := 1885) (by decide) g1_504050101_582) (rings_cat (Hd1_504050101.rows (lo := 2467) (n := 2267) (by decide) g1_504050101_2467) (Hd1_504050101.rows (lo := 4734) (n := 1026) (by decide) g1_504050101_4734))))
theorem d1_504050101 : Dead 769 451 (fun k => 1 ≤ k) p1_504050101 := dead_of (by decide) (closed_of Hd1_504050101 G1_504050101 (Hd1_504050101.split tr1_504050101 tf1_504050101 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_504050101_0) (List.all_eq_true.mp r1_504050101_1)))) _ (fun k h => h) hT1
end K8
