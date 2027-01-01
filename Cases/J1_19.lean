import Cases.Tgt
import Cases.E1_19_0
import Cases.E1_19_1
import Cases.E1_19_2
import Cases.E1_19_3
import Cases.E1_19_4
import Cases.E1_19_5
import Cases.E1_19_6
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_19 : Head 769 451 1 true p1_19 PR1_19 4000 2990 0 U1_19 188 4234 2913600 49391 := head_ok invOK h1_19
theorem G1_19 : ∀ r < 5760, RingOK PR1_19 4000 2990 U1_19 r := rings_all (rings_cat (Hd1_19.rows (lo := 0) (n := 195) (by decide) g1_19_0) (rings_cat (Hd1_19.rows (lo := 195) (n := 205) (by decide) g1_19_195) (rings_cat (Hd1_19.rows (lo := 400) (n := 200) (by decide) g1_19_400) (rings_cat (Hd1_19.rows (lo := 600) (n := 462) (by decide) g1_19_600) (rings_cat (Hd1_19.rows (lo := 1062) (n := 935) (by decide) g1_19_1062) (rings_cat (Hd1_19.rows (lo := 1997) (n := 1026) (by decide) g1_19_1997) (rings_cat (Hd1_19.rows (lo := 3023) (n := 933) (by decide) g1_19_3023) (rings_cat (Hd1_19.rows (lo := 3956) (n := 896) (by decide) g1_19_3956) (rings_cat (Hd1_19.rows (lo := 4852) (n := 866) (by decide) g1_19_4852) (Hd1_19.rows (lo := 5718) (n := 42) (by decide) g1_19_5718))))))))))
theorem d1_19 : Dead 769 451 (fun k => 1 ≤ k) p1_19 := dead_of (by decide) (closed_of Hd1_19 G1_19 (Hd1_19.right (by decide) (by decide) r1_19)) _ (fun k h => h) hT1
end K8
