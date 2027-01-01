import Cases.Tgt
import Cases.E1_6_0
import Cases.E1_6_1
import Cases.E1_6_2
import Cases.E1_6_3
import Cases.E1_6_4
import Cases.E1_6_5
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_6 : Head 769 451 1 true p1_6 PR1_6 4000 3419 181 U1_6 188 2563 2913600 50001 := head_ok invOK h1_6
theorem G1_6 : ∀ r < 5760, RingOK PR1_6 4000 3419 U1_6 r := rings_all (rings_cat (Hd1_6.rows (lo := 0) (n := 241) (by decide) g1_6_0) (rings_cat (Hd1_6.rows (lo := 241) (n := 238) (by decide) g1_6_241) (rings_cat (Hd1_6.rows (lo := 479) (n := 206) (by decide) g1_6_479) (rings_cat (Hd1_6.rows (lo := 685) (n := 922) (by decide) g1_6_685) (rings_cat (Hd1_6.rows (lo := 1607) (n := 871) (by decide) g1_6_1607) (rings_cat (Hd1_6.rows (lo := 2478) (n := 840) (by decide) g1_6_2478) (rings_cat (Hd1_6.rows (lo := 3318) (n := 1014) (by decide) g1_6_3318) (rings_cat (Hd1_6.rows (lo := 4332) (n := 1053) (by decide) g1_6_4332) (Hd1_6.rows (lo := 5385) (n := 375) (by decide) g1_6_5385)))))))))
theorem d1_6 : Dead 769 451 (fun k => 1 ≤ k) p1_6 := dead_of (by decide) (closed_of Hd1_6 G1_6 (Hd1_6.right (by decide) (by decide) r1_6)) _ (fun k h => h) hT1
end K8
