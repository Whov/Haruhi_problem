import Cases.Tgt
import Cases.E1_9_0
import Cases.E1_9_1
import Cases.E1_9_2
import Cases.E1_9_3
import Cases.E1_9_4
import Cases.E1_9_5
import Cases.E1_9_6
import Cases.E1_9_7
import Cases.E1_9_8
import Cases.E1_9_9
import Cases.E1_9_10
import Cases.E1_9_11
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_9 : Head 769 451 1 true p1_9 PR1_9 3125 2351 0 U1_9 188 873 2306600 8252 := head_ok invOK h1_9
theorem G1_9 : ∀ r < 5760, RingOK PR1_9 3125 2351 U1_9 r := rings_all (rings_cat (Hd1_9.rows (lo := 0) (n := 79) (by decide) g1_9_0) (rings_cat (Hd1_9.rows (lo := 79) (n := 98) (by decide) g1_9_79) (rings_cat (Hd1_9.rows (lo := 177) (n := 131) (by decide) g1_9_177) (rings_cat (Hd1_9.rows (lo := 308) (n := 138) (by decide) g1_9_308) (rings_cat (Hd1_9.rows (lo := 446) (n := 143) (by decide) g1_9_446) (rings_cat (Hd1_9.rows (lo := 589) (n := 111) (by decide) g1_9_589) (rings_cat (Hd1_9.rows (lo := 700) (n := 235) (by decide) g1_9_700) (rings_cat (Hd1_9.rows (lo := 935) (n := 475) (by decide) g1_9_935) (rings_cat (Hd1_9.rows (lo := 1410) (n := 499) (by decide) g1_9_1410) (rings_cat (Hd1_9.rows (lo := 1909) (n := 568) (by decide) g1_9_1909) (rings_cat (Hd1_9.rows (lo := 2477) (n := 564) (by decide) g1_9_2477) (rings_cat (Hd1_9.rows (lo := 3041) (n := 501) (by decide) g1_9_3041) (rings_cat (Hd1_9.rows (lo := 3542) (n := 550) (by decide) g1_9_3542) (rings_cat (Hd1_9.rows (lo := 4092) (n := 557) (by decide) g1_9_4092) (rings_cat (Hd1_9.rows (lo := 4649) (n := 496) (by decide) g1_9_4649) (Hd1_9.rows (lo := 5145) (n := 615) (by decide) g1_9_5145))))))))))))))))
theorem d1_9 : Dead 769 451 (fun k => 1 ≤ k) p1_9 := dead_of (by decide) (closed_of Hd1_9 G1_9 (Hd1_9.right (by decide) (by decide) r1_9)) _ (fun k h => h) hT1
end K8
