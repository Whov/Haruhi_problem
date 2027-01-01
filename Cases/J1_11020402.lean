import Cases.Tgt
import Cases.E1_11020402_0
import Cases.E1_11020402_1
import Cases.E1_11020402_2
import Cases.E1_11020402_3
import Cases.E1_11020402_4
import Cases.E1_11020402_5
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_11020402 : Head 769 451 1 true p1_11020402 PR1_11020402 3055 2235 61 U1_11020402 784 4276 2220840 5497 := head_ok invOK h1_11020402
theorem G1_11020402 : ∀ r < 5760, RingOK PR1_11020402 3055 2235 U1_11020402 r := rings_all (rings_cat (Hd1_11020402.rows (lo := 0) (n := 164) (by decide) g1_11020402_0) (rings_cat (Hd1_11020402.rows (lo := 164) (n := 209) (by decide) g1_11020402_164) (rings_cat (Hd1_11020402.rows (lo := 373) (n := 270) (by decide) g1_11020402_373) (rings_cat (Hd1_11020402.rows (lo := 643) (n := 635) (by decide) g1_11020402_643) (rings_cat (Hd1_11020402.rows (lo := 1278) (n := 894) (by decide) g1_11020402_1278) (rings_cat (Hd1_11020402.rows (lo := 2172) (n := 1069) (by decide) g1_11020402_2172) (rings_cat (Hd1_11020402.rows (lo := 3241) (n := 968) (by decide) g1_11020402_3241) (rings_cat (Hd1_11020402.rows (lo := 4209) (n := 999) (by decide) g1_11020402_4209) (Hd1_11020402.rows (lo := 5208) (n := 552) (by decide) g1_11020402_5208)))))))))
theorem d1_11020402 : Dead 769 451 (fun k => 1 ≤ k) p1_11020402 := dead_of (by decide) (closed_of Hd1_11020402 G1_11020402 (Hd1_11020402.right (by decide) (by decide) r1_11020402)) _ (fun k h => h) hT1
end K8
