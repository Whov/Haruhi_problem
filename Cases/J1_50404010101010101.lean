import Cases.Tgt
import Cases.E1_50404010101010101_0
import Cases.E1_50404010101010101_1
import Cases.E1_50404010101010101_2
import Cases.E1_50404010101010101_3
import Cases.E1_50404010101010101_4
import Cases.E1_50404010101010101_5
import Cases.E1_50404010101010101_6
import Cases.E1_50404010101010101_7
import Cases.E1_50404010101010101_8
import Cases.E1_50404010101010101_9
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_50404010101010101 : Head 769 451 1 true p1_50404010101010101 PR1_50404010101010101 3945 3409 1640 U1_50404010101010101 725 1162 2694100 104010 := head_ok invOK h1_50404010101010101
theorem G1_50404010101010101 : ∀ r < 5760, RingOK PR1_50404010101010101 3945 3409 U1_50404010101010101 r := rings_all (rings_cat (Hd1_50404010101010101.rows (lo := 0) (n := 399) (by decide) g1_50404010101010101_0) (rings_cat (Hd1_50404010101010101.rows (lo := 399) (n := 1513) (by decide) g1_50404010101010101_399) (Hd1_50404010101010101.rows (lo := 1912) (n := 3848) (by decide) g1_50404010101010101_1912)))
theorem d1_50404010101010101 : Dead 769 451 (fun k => 1 ≤ k) p1_50404010101010101 := dead_of (by decide) (closed_of Hd1_50404010101010101 G1_50404010101010101 (Hd1_50404010101010101.split tr1_50404010101010101 tf1_50404010101010101 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_50404010101010101_0) (fa_cat (List.all_eq_true.mp r1_50404010101010101_1) (fa_cat (List.all_eq_true.mp r1_50404010101010101_2) (fa_cat (List.all_eq_true.mp r1_50404010101010101_3) (fa_cat (List.all_eq_true.mp r1_50404010101010101_4) (fa_cat (List.all_eq_true.mp r1_50404010101010101_5) (fa_cat (List.all_eq_true.mp r1_50404010101010101_6) (fa_cat (List.all_eq_true.mp r1_50404010101010101_7) (fa_cat (List.all_eq_true.mp r1_50404010101010101_8) (fa_cat (List.all_eq_true.mp r1_50404010101010101_9) (fa_cat (List.all_eq_true.mp r1_50404010101010101_10) (fa_cat (List.all_eq_true.mp r1_50404010101010101_11) (fa_cat (List.all_eq_true.mp r1_50404010101010101_12) (fa_cat (List.all_eq_true.mp r1_50404010101010101_13) (fa_cat (List.all_eq_true.mp r1_50404010101010101_14) (List.all_eq_true.mp r1_50404010101010101_15)))))))))))))))))) _ (fun k h => h) hT1
end K8
