import Cases.Tgt
import Cases.E1_27_0
import Cases.E1_27_1
import Cases.E1_27_2
import Cases.E1_27_3
import Cases.E1_27_4
import Cases.E1_27_5
import Cases.E1_27_6
import Cases.E1_27_7
import Cases.E1_27_8
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_27 : Head 769 451 1 true p1_27 PR1_27 3440 2558 0 U1_27 188 1736 2525120 23039 := head_ok invOK h1_27
theorem G1_27 : ∀ r < 5760, RingOK PR1_27 3440 2558 U1_27 r := rings_all (rings_cat (Hd1_27.rows (lo := 0) (n := 156) (by decide) g1_27_0) (rings_cat (Hd1_27.rows (lo := 156) (n := 130) (by decide) g1_27_156) (rings_cat (Hd1_27.rows (lo := 286) (n := 158) (by decide) g1_27_286) (rings_cat (Hd1_27.rows (lo := 444) (n := 138) (by decide) g1_27_444) (rings_cat (Hd1_27.rows (lo := 582) (n := 125) (by decide) g1_27_582) (rings_cat (Hd1_27.rows (lo := 707) (n := 660) (by decide) g1_27_707) (rings_cat (Hd1_27.rows (lo := 1367) (n := 576) (by decide) g1_27_1367) (rings_cat (Hd1_27.rows (lo := 1943) (n := 712) (by decide) g1_27_1943) (rings_cat (Hd1_27.rows (lo := 2655) (n := 726) (by decide) g1_27_2655) (rings_cat (Hd1_27.rows (lo := 3381) (n := 637) (by decide) g1_27_3381) (rings_cat (Hd1_27.rows (lo := 4018) (n := 762) (by decide) g1_27_4018) (rings_cat (Hd1_27.rows (lo := 4780) (n := 776) (by decide) g1_27_4780) (Hd1_27.rows (lo := 5556) (n := 204) (by decide) g1_27_5556)))))))))))))
theorem d1_27 : Dead 769 451 (fun k => 1 ≤ k) p1_27 := dead_of (by decide) (closed_of Hd1_27 G1_27 (Hd1_27.right (by decide) (by decide) r1_27)) _ (fun k h => h) hT1
end K8
