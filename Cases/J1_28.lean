import Cases.Tgt
import Cases.E1_28_0
import Cases.E1_28_1
import Cases.E1_28_2
import Cases.E1_28_3
import Cases.E1_28_4
import Cases.E1_28_5
import Cases.E1_28_6
import Cases.E1_28_7
import Cases.E1_28_8
import Cases.E1_28_9
import Cases.E1_28_10
import Cases.E1_28_11
import Cases.E1_28_12
import Cases.E1_28_13
import Cases.E1_28_14
import Cases.E1_28_15
import Cases.E1_28_16
import Cases.E1_28_17
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_28 : Head 769 451 1 true p1_28 PR1_28 3195 2484 0 U1_28 1090 1738 2354190 12595 := head_ok invOK h1_28
theorem G1_28 : ∀ r < 5760, RingOK PR1_28 3195 2484 U1_28 r := rings_all (rings_cat (Hd1_28.rows (lo := 0) (n := 51) (by decide) g1_28_0) (rings_cat (Hd1_28.rows (lo := 51) (n := 56) (by decide) g1_28_51) (rings_cat (Hd1_28.rows (lo := 107) (n := 78) (by decide) g1_28_107) (rings_cat (Hd1_28.rows (lo := 185) (n := 67) (by decide) g1_28_185) (rings_cat (Hd1_28.rows (lo := 252) (n := 57) (by decide) g1_28_252) (rings_cat (Hd1_28.rows (lo := 309) (n := 64) (by decide) g1_28_309) (rings_cat (Hd1_28.rows (lo := 373) (n := 85) (by decide) g1_28_373) (rings_cat (Hd1_28.rows (lo := 458) (n := 54) (by decide) g1_28_458) (rings_cat (Hd1_28.rows (lo := 512) (n := 53) (by decide) g1_28_512) (rings_cat (Hd1_28.rows (lo := 565) (n := 65) (by decide) g1_28_565) (rings_cat (Hd1_28.rows (lo := 630) (n := 48) (by decide) g1_28_630) (rings_cat (Hd1_28.rows (lo := 678) (n := 135) (by decide) g1_28_678) (rings_cat (Hd1_28.rows (lo := 813) (n := 447) (by decide) g1_28_813) (rings_cat (Hd1_28.rows (lo := 1260) (n := 407) (by decide) g1_28_1260) (rings_cat (Hd1_28.rows (lo := 1667) (n := 423) (by decide) g1_28_1667) (rings_cat (Hd1_28.rows (lo := 2090) (n := 551) (by decide) g1_28_2090) (rings_cat (Hd1_28.rows (lo := 2641) (n := 426) (by decide) g1_28_2641) (rings_cat (Hd1_28.rows (lo := 3067) (n := 423) (by decide) g1_28_3067) (rings_cat (Hd1_28.rows (lo := 3490) (n := 403) (by decide) g1_28_3490) (rings_cat (Hd1_28.rows (lo := 3893) (n := 507) (by decide) g1_28_3893) (rings_cat (Hd1_28.rows (lo := 4400) (n := 415) (by decide) g1_28_4400) (rings_cat (Hd1_28.rows (lo := 4815) (n := 485) (by decide) g1_28_4815) (rings_cat (Hd1_28.rows (lo := 5300) (n := 361) (by decide) g1_28_5300) (Hd1_28.rows (lo := 5661) (n := 99) (by decide) g1_28_5661))))))))))))))))))))))))
theorem d1_28 : Dead 769 451 (fun k => 1 ≤ k) p1_28 := dead_of (by decide) (closed_of Hd1_28 G1_28 (Hd1_28.split tr1_28 tf1_28 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_28_0) (fa_cat (List.all_eq_true.mp r1_28_1) (fa_cat (List.all_eq_true.mp r1_28_2) (List.all_eq_true.mp r1_28_3)))))) _ (fun k h => h) hT1
end K8
