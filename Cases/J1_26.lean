import Cases.Tgt
import Cases.E1_26_0
import Cases.E1_26_1
import Cases.E1_26_2
import Cases.E1_26_3
import Cases.E1_26_4
import Cases.E1_26_5
import Cases.E1_26_6
import Cases.E1_26_7
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_26 : Head 769 451 1 true p1_26 PR1_26 3650 2983 0 U1_26 639 4432 2670250 33734 := head_ok invOK h1_26
theorem G1_26 : ∀ r < 5760, RingOK PR1_26 3650 2983 U1_26 r := rings_all (rings_cat (Hd1_26.rows (lo := 0) (n := 176) (by decide) g1_26_0) (rings_cat (Hd1_26.rows (lo := 176) (n := 166) (by decide) g1_26_176) (rings_cat (Hd1_26.rows (lo := 342) (n := 171) (by decide) g1_26_342) (rings_cat (Hd1_26.rows (lo := 513) (n := 119) (by decide) g1_26_513) (rings_cat (Hd1_26.rows (lo := 632) (n := 289) (by decide) g1_26_632) (rings_cat (Hd1_26.rows (lo := 921) (n := 851) (by decide) g1_26_921) (rings_cat (Hd1_26.rows (lo := 1772) (n := 727) (by decide) g1_26_1772) (rings_cat (Hd1_26.rows (lo := 2499) (n := 806) (by decide) g1_26_2499) (rings_cat (Hd1_26.rows (lo := 3305) (n := 899) (by decide) g1_26_3305) (rings_cat (Hd1_26.rows (lo := 4204) (n := 782) (by decide) g1_26_4204) (Hd1_26.rows (lo := 4986) (n := 774) (by decide) g1_26_4986)))))))))))
theorem d1_26 : Dead 769 451 (fun k => 1 ≤ k) p1_26 := dead_of (by decide) (closed_of Hd1_26 G1_26 (Hd1_26.right (by decide) (by decide) r1_26)) _ (fun k h => h) hT1
end K8
