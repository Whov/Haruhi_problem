import Cases.Tgt
import Cases.E1_30_0
import Cases.E1_30_1
import Cases.E1_30_2
import Cases.E1_30_3
import Cases.E1_30_4
import Cases.E1_30_5
import Cases.E1_30_6
import Cases.E1_30_7
import Cases.E1_30_8
import Cases.E1_30_9
import Cases.E1_30_10
import Cases.E1_30_11
import Cases.E1_30_12
import Cases.E1_30_13
import Cases.E1_30_14
import Cases.E1_30_15
import Cases.E1_30_16
import Cases.E1_30_17
import Cases.E1_30_18
import Cases.E1_30_19
import Cases.E1_30_20
import Cases.E1_30_21
import Cases.E1_30_22
import Cases.E1_30_23
import Cases.E1_30_24
import Cases.E1_30_25
import Cases.E1_30_26
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_30 : Head 769 451 1 true p1_30 PR1_30 2978 2270 0 U1_30 1090 2771 2203716 2275 := head_ok invOK h1_30
theorem G1_30 : ∀ r < 5760, RingOK PR1_30 2978 2270 U1_30 r := rings_all (rings_cat (Hd1_30.rows (lo := 0) (n := 38) (by decide) g1_30_0) (rings_cat (Hd1_30.rows (lo := 38) (n := 13) (by decide) g1_30_38) (rings_cat (Hd1_30.rows (lo := 51) (n := 18) (by decide) g1_30_51) (rings_cat (Hd1_30.rows (lo := 69) (n := 60) (by decide) g1_30_69) (rings_cat (Hd1_30.rows (lo := 129) (n := 43) (by decide) g1_30_129) (rings_cat (Hd1_30.rows (lo := 172) (n := 39) (by decide) g1_30_172) (rings_cat (Hd1_30.rows (lo := 211) (n := 36) (by decide) g1_30_211) (rings_cat (Hd1_30.rows (lo := 247) (n := 61) (by decide) g1_30_247) (rings_cat (Hd1_30.rows (lo := 308) (n := 28) (by decide) g1_30_308) (rings_cat (Hd1_30.rows (lo := 336) (n := 43) (by decide) g1_30_336) (rings_cat (Hd1_30.rows (lo := 379) (n := 40) (by decide) g1_30_379) (rings_cat (Hd1_30.rows (lo := 419) (n := 56) (by decide) g1_30_419) (rings_cat (Hd1_30.rows (lo := 475) (n := 44) (by decide) g1_30_475) (rings_cat (Hd1_30.rows (lo := 519) (n := 44) (by decide) g1_30_519) (rings_cat (Hd1_30.rows (lo := 563) (n := 43) (by decide) g1_30_563) (rings_cat (Hd1_30.rows (lo := 606) (n := 17) (by decide) g1_30_606) (rings_cat (Hd1_30.rows (lo := 623) (n := 38) (by decide) g1_30_623) (rings_cat (Hd1_30.rows (lo := 661) (n := 19) (by decide) g1_30_661) (rings_cat (Hd1_30.rows (lo := 680) (n := 28) (by decide) g1_30_680) (rings_cat (Hd1_30.rows (lo := 708) (n := 193) (by decide) g1_30_708) (rings_cat (Hd1_30.rows (lo := 901) (n := 219) (by decide) g1_30_901) (rings_cat (Hd1_30.rows (lo := 1120) (n := 289) (by decide) g1_30_1120) (rings_cat (Hd1_30.rows (lo := 1409) (n := 229) (by decide) g1_30_1409) (rings_cat (Hd1_30.rows (lo := 1638) (n := 184) (by decide) g1_30_1638) (rings_cat (Hd1_30.rows (lo := 1822) (n := 223) (by decide) g1_30_1822) (rings_cat (Hd1_30.rows (lo := 2045) (n := 234) (by decide) g1_30_2045) (rings_cat (Hd1_30.rows (lo := 2279) (n := 314) (by decide) g1_30_2279) (rings_cat (Hd1_30.rows (lo := 2593) (n := 205) (by decide) g1_30_2593) (rings_cat (Hd1_30.rows (lo := 2798) (n := 328) (by decide) g1_30_2798) (rings_cat (Hd1_30.rows (lo := 3126) (n := 361) (by decide) g1_30_3126) (rings_cat (Hd1_30.rows (lo := 3487) (n := 304) (by decide) g1_30_3487) (rings_cat (Hd1_30.rows (lo := 3791) (n := 334) (by decide) g1_30_3791) (rings_cat (Hd1_30.rows (lo := 4125) (n := 346) (by decide) g1_30_4125) (rings_cat (Hd1_30.rows (lo := 4471) (n := 247) (by decide) g1_30_4471) (rings_cat (Hd1_30.rows (lo := 4718) (n := 318) (by decide) g1_30_4718) (rings_cat (Hd1_30.rows (lo := 5036) (n := 336) (by decide) g1_30_5036) (rings_cat (Hd1_30.rows (lo := 5372) (n := 260) (by decide) g1_30_5372) (Hd1_30.rows (lo := 5632) (n := 128) (by decide) g1_30_5632))))))))))))))))))))))))))))))))))))))
theorem d1_30 : Dead 769 451 (fun k => 1 ≤ k) p1_30 := dead_of (by decide) (closed_of Hd1_30 G1_30 (Hd1_30.split tr1_30 tf1_30 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_30_0) (fa_cat (List.all_eq_true.mp r1_30_1) (List.all_eq_true.mp r1_30_2))))) _ (fun k h => h) hT1
end K8
