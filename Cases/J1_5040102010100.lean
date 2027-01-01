import Cases.Tgt
import Cases.E1_5040102010100_0
import Cases.E1_5040102010100_1
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_5040102010100 : Head 769 451 1 true p1_5040102010100 PR1_5040102010100 3945 2832 2195 U1_5040102010100 478 3086 2724840 104808 := head_ok invOK h1_5040102010100
theorem G1_5040102010100 : ∀ r < 5760, RingOK PR1_5040102010100 3945 2832 U1_5040102010100 r := rings_all (rings_cat (Hd1_5040102010100.rows (lo := 0) (n := 555) (by decide) g1_5040102010100_0) (rings_cat (Hd1_5040102010100.rows (lo := 555) (n := 2638) (by decide) g1_5040102010100_555) (Hd1_5040102010100.rows (lo := 3193) (n := 2567) (by decide) g1_5040102010100_3193)))
theorem d1_5040102010100 : Dead 769 451 (fun k => 1 ≤ k) p1_5040102010100 := dead_of (by decide) (closed_of Hd1_5040102010100 G1_5040102010100 (Hd1_5040102010100.right (by decide) (by decide) r1_5040102010100)) _ (fun k h => h) hT1
end K8
