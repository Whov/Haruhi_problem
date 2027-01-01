import Cases.Tgt
import Cases.E1_5040101010100_0
import Cases.E1_5040101010100_1
import Cases.E1_5040101010100_2
import Cases.E1_5040101010100_3
import Cases.E1_5040101010100_4
import Cases.E1_5040101010100_5
import Cases.E1_5040101010100_6
import Cases.E1_5040101010100_7
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_5040101010100 : Head 769 451 1 true p1_5040101010100 PR1_5040101010100 3945 3214 1775 U1_5040101010100 478 2066 2724840 104770 := head_ok invOK h1_5040101010100
theorem G1_5040101010100 : ∀ r < 5760, RingOK PR1_5040101010100 3945 3214 U1_5040101010100 r := rings_all (rings_cat (Hd1_5040101010100.rows (lo := 0) (n := 465) (by decide) g1_5040101010100_0) (rings_cat (Hd1_5040101010100.rows (lo := 465) (n := 1584) (by decide) g1_5040101010100_465) (rings_cat (Hd1_5040101010100.rows (lo := 2049) (n := 3024) (by decide) g1_5040101010100_2049) (Hd1_5040101010100.rows (lo := 5073) (n := 687) (by decide) g1_5040101010100_5073))))
theorem d1_5040101010100 : Dead 769 451 (fun k => 1 ≤ k) p1_5040101010100 := dead_of (by decide) (closed_of Hd1_5040101010100 G1_5040101010100 (Hd1_5040101010100.split tr1_5040101010100 tf1_5040101010100 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_5040101010100_0) (fa_cat (List.all_eq_true.mp r1_5040101010100_1) (fa_cat (List.all_eq_true.mp r1_5040101010100_2) (List.all_eq_true.mp r1_5040101010100_3)))))) _ (fun k h => h) hT1
end K8
