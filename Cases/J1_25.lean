import Cases.Tgt
import Cases.E1_25_0
import Cases.E1_25_1
import Cases.E1_25_2
import Cases.E1_25_3
import Cases.E1_25_4
import Cases.E1_25_5
import Cases.E1_25_6
import Cases.E1_25_7
import Cases.E1_25_8
import Cases.E1_25_9
import Cases.E1_25_10
import Cases.E1_25_11
import Cases.E1_25_12
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_25 : Head 769 451 1 true p1_25 PR1_25 3300 2584 0 U1_25 1090 2535 2427000 17585 := head_ok invOK h1_25
theorem G1_25 : ∀ r < 5760, RingOK PR1_25 3300 2584 U1_25 r := rings_all (rings_cat (Hd1_25.rows (lo := 0) (n := 101) (by decide) g1_25_0) (rings_cat (Hd1_25.rows (lo := 101) (n := 129) (by decide) g1_25_101) (rings_cat (Hd1_25.rows (lo := 230) (n := 94) (by decide) g1_25_230) (rings_cat (Hd1_25.rows (lo := 324) (n := 80) (by decide) g1_25_324) (rings_cat (Hd1_25.rows (lo := 404) (n := 120) (by decide) g1_25_404) (rings_cat (Hd1_25.rows (lo := 524) (n := 82) (by decide) g1_25_524) (rings_cat (Hd1_25.rows (lo := 606) (n := 54) (by decide) g1_25_606) (rings_cat (Hd1_25.rows (lo := 660) (n := 193) (by decide) g1_25_660) (rings_cat (Hd1_25.rows (lo := 853) (n := 525) (by decide) g1_25_853) (rings_cat (Hd1_25.rows (lo := 1378) (n := 512) (by decide) g1_25_1378) (rings_cat (Hd1_25.rows (lo := 1890) (n := 531) (by decide) g1_25_1890) (rings_cat (Hd1_25.rows (lo := 2421) (n := 507) (by decide) g1_25_2421) (rings_cat (Hd1_25.rows (lo := 2928) (n := 615) (by decide) g1_25_2928) (rings_cat (Hd1_25.rows (lo := 3543) (n := 595) (by decide) g1_25_3543) (rings_cat (Hd1_25.rows (lo := 4138) (n := 470) (by decide) g1_25_4138) (rings_cat (Hd1_25.rows (lo := 4608) (n := 415) (by decide) g1_25_4608) (rings_cat (Hd1_25.rows (lo := 5023) (n := 588) (by decide) g1_25_5023) (Hd1_25.rows (lo := 5611) (n := 149) (by decide) g1_25_5611))))))))))))))))))
theorem d1_25 : Dead 769 451 (fun k => 1 ≤ k) p1_25 := dead_of (by decide) (closed_of Hd1_25 G1_25 (Hd1_25.split tr1_25 tf1_25 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_25_0) (fa_cat (List.all_eq_true.mp r1_25_1) (List.all_eq_true.mp r1_25_2))))) _ (fun k h => h) hT1
end K8
