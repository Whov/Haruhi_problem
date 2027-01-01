import Cases.Tgt
import Cases.E1_11020401_0
import Cases.E1_11020401_1
import Cases.E1_11020401_2
import Cases.E1_11020401_3
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_11020401 : Head 769 451 1 true p1_11020401 PR1_11020401 3650 2656 0 U1_11020401 333 959 2627350 32507 := head_ok invOK h1_11020401
theorem G1_11020401 : ∀ r < 5760, RingOK PR1_11020401 3650 2656 U1_11020401 r := rings_all (rings_cat (Hd1_11020401.rows (lo := 0) (n := 336) (by decide) g1_11020401_0) (rings_cat (Hd1_11020401.rows (lo := 336) (n := 544) (by decide) g1_11020401_336) (rings_cat (Hd1_11020401.rows (lo := 880) (n := 1712) (by decide) g1_11020401_880) (rings_cat (Hd1_11020401.rows (lo := 2592) (n := 1427) (by decide) g1_11020401_2592) (rings_cat (Hd1_11020401.rows (lo := 4019) (n := 1563) (by decide) g1_11020401_4019) (Hd1_11020401.rows (lo := 5582) (n := 178) (by decide) g1_11020401_5582))))))
theorem d1_11020401 : Dead 769 451 (fun k => 1 ≤ k) p1_11020401 := dead_of (by decide) (closed_of Hd1_11020401 G1_11020401 (Hd1_11020401.right (by decide) (by decide) r1_11020401)) _ (fun k h => h) hT1
end K8
