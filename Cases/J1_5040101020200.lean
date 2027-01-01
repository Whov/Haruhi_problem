import Cases.Tgt
import Cases.E1_5040101020200_0
import Cases.E1_5040101020200_1
import Cases.E1_5040101020200_2
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_5040101020200 : Head 769 451 1 true p1_5040101020200 PR1_5040101020200 4000 3035 2373 U1_5040101020200 478 5035 2818800 50609 := head_ok invOK h1_5040101020200
theorem G1_5040101020200 : ∀ r < 5760, RingOK PR1_5040101020200 4000 3035 U1_5040101020200 r := rings_all (rings_cat (Hd1_5040101020200.rows (lo := 0) (n := 629) (by decide) g1_5040101020200_0) (rings_cat (Hd1_5040101020200.rows (lo := 629) (n := 2425) (by decide) g1_5040101020200_629) (Hd1_5040101020200.rows (lo := 3054) (n := 2706) (by decide) g1_5040101020200_3054)))
theorem d1_5040101020200 : Dead 769 451 (fun k => 1 ≤ k) p1_5040101020200 := dead_of (by decide) (closed_of Hd1_5040101020200 G1_5040101020200 (Hd1_5040101020200.right (by decide) (by decide) r1_5040101020200)) _ (fun k h => h) hT1
end K8
