import Cases.Tgt
import Cases.E1_504050301_0
import Cases.E1_504050301_1
import Cases.E1_504050301_2
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_504050301 : Head 769 451 1 true p1_504050301 PR1_504050301 3945 2931 2163 U1_504050301 231 3570 2779335 81940 := head_ok invOK h1_504050301
theorem G1_504050301 : ∀ r < 5760, RingOK PR1_504050301 3945 2931 U1_504050301 r := rings_all (rings_cat (Hd1_504050301.rows (lo := 0) (n := 422) (by decide) g1_504050301_0) (rings_cat (Hd1_504050301.rows (lo := 422) (n := 950) (by decide) g1_504050301_422) (rings_cat (Hd1_504050301.rows (lo := 1372) (n := 2097) (by decide) g1_504050301_1372) (Hd1_504050301.rows (lo := 3469) (n := 2291) (by decide) g1_504050301_3469))))
theorem d1_504050301 : Dead 769 451 (fun k => 1 ≤ k) p1_504050301 := dead_of (by decide) (closed_of Hd1_504050301 G1_504050301 (Hd1_504050301.right (by decide) (by decide) r1_504050301)) _ (fun k h => h) hT1
end K8
