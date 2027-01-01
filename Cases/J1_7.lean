import Cases.Tgt
import Cases.E1_7_0
import Cases.E1_7_1
import Cases.E1_7_2
import Cases.E1_7_3
import Cases.E1_7_4
import Cases.E1_7_5
import Cases.E1_7_6
import Cases.E1_7_7
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_7 : Head 769 451 1 true p1_7 PR1_7 3650 2779 0 U1_7 188 54 2670800 32980 := head_ok invOK h1_7
theorem G1_7 : ∀ r < 5760, RingOK PR1_7 3650 2779 U1_7 r := rings_all (rings_cat (Hd1_7.rows (lo := 0) (n := 150) (by decide) g1_7_0) (rings_cat (Hd1_7.rows (lo := 150) (n := 159) (by decide) g1_7_150) (rings_cat (Hd1_7.rows (lo := 309) (n := 158) (by decide) g1_7_309) (rings_cat (Hd1_7.rows (lo := 467) (n := 201) (by decide) g1_7_467) (rings_cat (Hd1_7.rows (lo := 668) (n := 310) (by decide) g1_7_668) (rings_cat (Hd1_7.rows (lo := 978) (n := 808) (by decide) g1_7_978) (rings_cat (Hd1_7.rows (lo := 1786) (n := 767) (by decide) g1_7_1786) (rings_cat (Hd1_7.rows (lo := 2553) (n := 809) (by decide) g1_7_2553) (rings_cat (Hd1_7.rows (lo := 3362) (n := 757) (by decide) g1_7_3362) (rings_cat (Hd1_7.rows (lo := 4119) (n := 842) (by decide) g1_7_4119) (Hd1_7.rows (lo := 4961) (n := 799) (by decide) g1_7_4961)))))))))))
theorem d1_7 : Dead 769 451 (fun k => 1 ≤ k) p1_7 := dead_of (by decide) (closed_of Hd1_7 G1_7 (Hd1_7.right (by decide) (by decide) r1_7)) _ (fun k h => h) hT1
end K8
