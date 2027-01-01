import Cases.Tgt
import Cases.E1_14_0
import Cases.E1_14_1
import Cases.E1_14_2
import Cases.E1_14_3
import Cases.E1_14_4
import Cases.E1_14_5
import Cases.E1_14_6
import Cases.E1_14_7
import Cases.E1_14_8
import Cases.E1_14_9
import Cases.E1_14_10
import Cases.E1_14_11
import Cases.E1_14_12
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_14 : Head 769 451 1 true p1_14 PR1_14 3440 3248 0 U1_14 1090 1969 2524080 24769 := head_ok invOK h1_14
theorem G1_14_150_6 : 3440 < rP PR1_14 150 → U1_14 &&& rm 150 = 0 → Good NF (ruleN PR1_14 3440 3248) (rS' U1_14 3440 (rP PR1_14 150) 150 6) := fun a b => place_ok (a := 150) (j := 6) (B := 11) (ps := [([], 51539607551), ([34], 51539607551), ([34, 34], 51539607551), ([34, 34, 34], 51539607551), ([34, 34, 34, 34], 64424509439), ([34, 34, 34, 34, 32], 51539607551), ([34, 34, 34, 34, 32, 34], 51539607551), ([34, 34, 34, 34, 32, 34, 34], 51539607551), ([34, 34, 34, 34, 32, 34, 34, 34], 51539607551), ([34, 34, 34, 34, 32, 34, 34, 34, 34], 64424509439), ([34, 34, 34, 34, 32, 34, 34, 34, 34, 32], 51539607551), ([34, 34, 34, 34, 32, 34, 34, 34, 34, 32, 34], 68719476735)]) Hd1_14.fair (le_trans Hd1_14.hk (by decide)) (le_trans Hd1_14.hG (by decide)) Hd1_14.hU (by decide) (by decide) (by decide +kernel) (fa_cons g1_14_150_6_0 (fa_cons g1_14_150_6_1 (fa_cons g1_14_150_6_2 (fa_cons g1_14_150_6_3 (fa_cons g1_14_150_6_4 (fa_cons g1_14_150_6_5 (fa_cons g1_14_150_6_6 (fa_cons g1_14_150_6_7 (fa_cons g1_14_150_6_8 (fa_cons g1_14_150_6_9 (fa_cons g1_14_150_6_10 (fa_cons g1_14_150_6_11 fa_nil)))))))))))) a b
theorem G1_14 : ∀ r < 5760, RingOK PR1_14 3440 3248 U1_14 r := rings_all (rings_cat (Hd1_14.rows (lo := 0) (n := 51) (by decide) g1_14_0) (rings_cat (Hd1_14.rows (lo := 51) (n := 99) (by decide) g1_14_51) (rings_cat (one_ring (gapR_ok Hd1_14.fair (le_trans Hd1_14.hk (by decide)) (le_trans Hd1_14.hG (by decide)) Hd1_14.hU (by decide) g1_14_150 (places (js := [6]) (by decide) (fa_cons G1_14_150_6 fa_nil)))) (rings_cat (Hd1_14.rows (lo := 151) (n := 94) (by decide) g1_14_151) (rings_cat (Hd1_14.rows (lo := 245) (n := 85) (by decide) g1_14_245) (rings_cat (Hd1_14.rows (lo := 330) (n := 101) (by decide) g1_14_330) (rings_cat (Hd1_14.rows (lo := 431) (n := 118) (by decide) g1_14_431) (rings_cat (Hd1_14.rows (lo := 549) (n := 123) (by decide) g1_14_549) (rings_cat (Hd1_14.rows (lo := 672) (n := 419) (by decide) g1_14_672) (rings_cat (Hd1_14.rows (lo := 1091) (n := 597) (by decide) g1_14_1091) (rings_cat (Hd1_14.rows (lo := 1688) (n := 503) (by decide) g1_14_1688) (rings_cat (Hd1_14.rows (lo := 2191) (n := 654) (by decide) g1_14_2191) (rings_cat (Hd1_14.rows (lo := 2845) (n := 579) (by decide) g1_14_2845) (rings_cat (Hd1_14.rows (lo := 3424) (n := 545) (by decide) g1_14_3424) (rings_cat (Hd1_14.rows (lo := 3969) (n := 665) (by decide) g1_14_3969) (rings_cat (Hd1_14.rows (lo := 4634) (n := 703) (by decide) g1_14_4634) (Hd1_14.rows (lo := 5337) (n := 423) (by decide) g1_14_5337)))))))))))))))))
theorem d1_14 : Dead 769 451 (fun k => 1 ≤ k) p1_14 := dead_of (by decide) (closed_of Hd1_14 G1_14 (Hd1_14.split tr1_14 tf1_14 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_14_0) (fa_cat (List.all_eq_true.mp r1_14_1) (List.all_eq_true.mp r1_14_2))))) _ (fun k h => h) hT1
end K8
