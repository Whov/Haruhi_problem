import Cases.Tgt
import Cases.E1_20_0
import Cases.E1_20_1
import Cases.E1_20_2
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_20 : Head 769 451 1 true p1_20 PR1_20 3945 3176 0 U1_20 188 699 2816480 105997 := head_ok invOK h1_20
theorem G1_20 : ∀ r < 5760, RingOK PR1_20 3945 3176 U1_20 r := rings_all (rings_cat (Hd1_20.rows (lo := 0) (n := 501) (by decide) g1_20_0) (rings_cat (Hd1_20.rows (lo := 501) (n := 1197) (by decide) g1_20_501) (rings_cat (Hd1_20.rows (lo := 1698) (n := 1986) (by decide) g1_20_1698) (rings_cat (Hd1_20.rows (lo := 3684) (n := 1963) (by decide) g1_20_3684) (Hd1_20.rows (lo := 5647) (n := 113) (by decide) g1_20_5647)))))
theorem d1_20 : Dead 769 451 (fun k => 1 ≤ k) p1_20 := dead_of (by decide) (closed_of Hd1_20 G1_20 (Hd1_20.right (by decide) (by decide) r1_20)) _ (fun k h => h) hT1
end K8
