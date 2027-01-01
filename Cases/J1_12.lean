import Cases.Tgt
import Cases.E1_12_0
import Cases.E1_12_1
import Cases.E1_12_2
import Cases.E1_12_3
import Cases.E1_12_4
import Cases.E1_12_5
import Cases.E1_12_6
import Cases.E1_12_7
import Cases.E1_12_8
import Cases.E1_12_9
import Cases.E1_12_10
import Cases.E1_12_11
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_12 : Head 769 451 1 true p1_12 PR1_12 3307 2583 0 U1_12 1090 1024 2431854 17910 := head_ok invOK h1_12
theorem G1_12 : ∀ r < 5760, RingOK PR1_12 3307 2583 U1_12 r := rings_all (rings_cat (Hd1_12.rows (lo := 0) (n := 51) (by decide) g1_12_0) (rings_cat (Hd1_12.rows (lo := 51) (n := 94) (by decide) g1_12_51) (rings_cat (Hd1_12.rows (lo := 145) (n := 118) (by decide) g1_12_145) (rings_cat (Hd1_12.rows (lo := 263) (n := 123) (by decide) g1_12_263) (rings_cat (Hd1_12.rows (lo := 386) (n := 99) (by decide) g1_12_386) (rings_cat (Hd1_12.rows (lo := 485) (n := 119) (by decide) g1_12_485) (rings_cat (Hd1_12.rows (lo := 604) (n := 114) (by decide) g1_12_604) (rings_cat (Hd1_12.rows (lo := 718) (n := 560) (by decide) g1_12_718) (rings_cat (Hd1_12.rows (lo := 1278) (n := 511) (by decide) g1_12_1278) (rings_cat (Hd1_12.rows (lo := 1789) (n := 480) (by decide) g1_12_1789) (rings_cat (Hd1_12.rows (lo := 2269) (n := 713) (by decide) g1_12_2269) (rings_cat (Hd1_12.rows (lo := 2982) (n := 581) (by decide) g1_12_2982) (rings_cat (Hd1_12.rows (lo := 3563) (n := 560) (by decide) g1_12_3563) (rings_cat (Hd1_12.rows (lo := 4123) (n := 684) (by decide) g1_12_4123) (rings_cat (Hd1_12.rows (lo := 4807) (n := 542) (by decide) g1_12_4807) (rings_cat (Hd1_12.rows (lo := 5349) (n := 408) (by decide) g1_12_5349) (Hd1_12.rows (lo := 5757) (n := 3) (by decide) g1_12_5757)))))))))))))))))
theorem d1_12 : Dead 769 451 (fun k => 1 ≤ k) p1_12 := dead_of (by decide) (closed_of Hd1_12 G1_12 (Hd1_12.split tr1_12 tf1_12 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_12_0) (List.all_eq_true.mp r1_12_1)))) _ (fun k h => h) hT1
end K8
