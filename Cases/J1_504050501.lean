import Cases.Tgt
import Cases.E1_504050501_0
import Cases.E1_504050501_1
import Cases.E1_504050501_2
import Cases.E1_504050501_3
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_504050501 : Head 769 451 1 true p1_504050501 PR1_504050501 4000 2965 1588 U1_504050501 231 2415 2850600 49954 := head_ok invOK h1_504050501
theorem G1_504050501 : ∀ r < 5760, RingOK PR1_504050501 4000 2965 U1_504050501 r := rings_all (rings_cat (Hd1_504050501.rows (lo := 0) (n := 487) (by decide) g1_504050501_0) (rings_cat (Hd1_504050501.rows (lo := 487) (n := 1074) (by decide) g1_504050501_487) (rings_cat (Hd1_504050501.rows (lo := 1561) (n := 1982) (by decide) g1_504050501_1561) (rings_cat (Hd1_504050501.rows (lo := 3543) (n := 1973) (by decide) g1_504050501_3543) (Hd1_504050501.rows (lo := 5516) (n := 244) (by decide) g1_504050501_5516)))))
theorem d1_504050501 : Dead 769 451 (fun k => 1 ≤ k) p1_504050501 := dead_of (by decide) (closed_of Hd1_504050501 G1_504050501 (Hd1_504050501.right (by decide) (by decide) r1_504050501)) _ (fun k h => h) hT1
end K8
