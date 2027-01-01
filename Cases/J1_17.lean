import Cases.Tgt
import Cases.E1_17_0
import Cases.E1_17_1
import Cases.E1_17_2
import Cases.E1_17_3
import Cases.E1_17_4
import Cases.E1_17_5
import Cases.E1_17_6
import Cases.E1_17_7
import Cases.E1_17_8
import Cases.E1_17_9
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_17 : Head 769 451 1 true p1_17 PR1_17 3440 2794 0 U1_17 188 1441 2525120 23275 := head_ok invOK h1_17
theorem G1_17 : ∀ r < 5760, RingOK PR1_17 3440 2794 U1_17 r := rings_all (rings_cat (Hd1_17.rows (lo := 0) (n := 126) (by decide) g1_17_0) (rings_cat (Hd1_17.rows (lo := 126) (n := 131) (by decide) g1_17_126) (rings_cat (Hd1_17.rows (lo := 257) (n := 166) (by decide) g1_17_257) (rings_cat (Hd1_17.rows (lo := 423) (n := 112) (by decide) g1_17_423) (rings_cat (Hd1_17.rows (lo := 535) (n := 148) (by decide) g1_17_535) (rings_cat (Hd1_17.rows (lo := 683) (n := 437) (by decide) g1_17_683) (rings_cat (Hd1_17.rows (lo := 1120) (n := 615) (by decide) g1_17_1120) (rings_cat (Hd1_17.rows (lo := 1735) (n := 698) (by decide) g1_17_1735) (rings_cat (Hd1_17.rows (lo := 2433) (n := 756) (by decide) g1_17_2433) (rings_cat (Hd1_17.rows (lo := 3189) (n := 736) (by decide) g1_17_3189) (rings_cat (Hd1_17.rows (lo := 3925) (n := 765) (by decide) g1_17_3925) (rings_cat (Hd1_17.rows (lo := 4690) (n := 690) (by decide) g1_17_4690) (Hd1_17.rows (lo := 5380) (n := 380) (by decide) g1_17_5380)))))))))))))
theorem d1_17 : Dead 769 451 (fun k => 1 ≤ k) p1_17 := dead_of (by decide) (closed_of Hd1_17 G1_17 (Hd1_17.right (by decide) (by decide) r1_17)) _ (fun k h => h) hT1
end K8
