import Cases.Tgt
import Cases.E1_29_0
import Cases.E1_29_1
import Cases.E1_29_2
import Cases.E1_29_3
import Cases.E1_29_4
import Cases.E1_29_5
import Cases.E1_29_6
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_29 : Head 769 451 1 true p1_29 PR1_29 3650 2923 0 U1_29 639 1842 2670250 33674 := head_ok invOK h1_29
theorem G1_29 : ∀ r < 5760, RingOK PR1_29 3650 2923 U1_29 r := rings_all (rings_cat (Hd1_29.rows (lo := 0) (n := 204) (by decide) g1_29_0) (rings_cat (Hd1_29.rows (lo := 204) (n := 158) (by decide) g1_29_204) (rings_cat (Hd1_29.rows (lo := 362) (n := 189) (by decide) g1_29_362) (rings_cat (Hd1_29.rows (lo := 551) (n := 165) (by decide) g1_29_551) (rings_cat (Hd1_29.rows (lo := 716) (n := 864) (by decide) g1_29_716) (rings_cat (Hd1_29.rows (lo := 1580) (n := 820) (by decide) g1_29_1580) (rings_cat (Hd1_29.rows (lo := 2400) (n := 833) (by decide) g1_29_2400) (rings_cat (Hd1_29.rows (lo := 3233) (n := 849) (by decide) g1_29_3233) (rings_cat (Hd1_29.rows (lo := 4082) (n := 933) (by decide) g1_29_4082) (Hd1_29.rows (lo := 5015) (n := 745) (by decide) g1_29_5015))))))))))
theorem d1_29 : Dead 769 451 (fun k => 1 ≤ k) p1_29 := dead_of (by decide) (closed_of Hd1_29 G1_29 (Hd1_29.right (by decide) (by decide) r1_29)) _ (fun k h => h) hT1
end K8
