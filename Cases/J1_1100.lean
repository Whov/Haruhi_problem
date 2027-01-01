import Cases.Tgt
import Cases.E1_1100_0
import Cases.E1_1100_1
import Cases.E1_1100_2
import Cases.E1_1100_3
import Cases.E1_1100_4
import Cases.E1_1100_5
import Cases.E1_1100_6
import Cases.E1_1100_7
import Cases.E1_1100_8
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_1100 : Head 769 451 1 true p1_1100 PR1_1100 3160 2534 0 U1_1100 988 4528 2317440 10855 := head_ok invOK h1_1100
theorem G1_1100 : ∀ r < 5760, RingOK PR1_1100 3160 2534 U1_1100 r := rings_all (rings_cat (Hd1_1100.rows (lo := 0) (n := 133) (by decide) g1_1100_0) (rings_cat (Hd1_1100.rows (lo := 133) (n := 167) (by decide) g1_1100_133) (rings_cat (Hd1_1100.rows (lo := 300) (n := 169) (by decide) g1_1100_300) (rings_cat (Hd1_1100.rows (lo := 469) (n := 175) (by decide) g1_1100_469) (rings_cat (Hd1_1100.rows (lo := 644) (n := 218) (by decide) g1_1100_644) (rings_cat (Hd1_1100.rows (lo := 862) (n := 741) (by decide) g1_1100_862) (rings_cat (Hd1_1100.rows (lo := 1603) (n := 580) (by decide) g1_1100_1603) (rings_cat (Hd1_1100.rows (lo := 2183) (n := 807) (by decide) g1_1100_2183) (rings_cat (Hd1_1100.rows (lo := 2990) (n := 670) (by decide) g1_1100_2990) (rings_cat (Hd1_1100.rows (lo := 3660) (n := 758) (by decide) g1_1100_3660) (rings_cat (Hd1_1100.rows (lo := 4418) (n := 767) (by decide) g1_1100_4418) (Hd1_1100.rows (lo := 5185) (n := 575) (by decide) g1_1100_5185))))))))))))
theorem d1_1100 : Dead 769 451 (fun k => 1 ≤ k) p1_1100 := dead_of (by decide) (closed_of Hd1_1100 G1_1100 (Hd1_1100.right (by decide) (by decide) r1_1100)) _ (fun k h => h) hT1
end K8
