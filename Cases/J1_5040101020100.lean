import Cases.Tgt
import Cases.E1_5040101020100_0
import Cases.E1_5040101020100_1
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_5040101020100 : Head 769 451 1 true p1_5040101020100 PR1_5040101020100 3945 3111 2341 U1_5040101020100 478 4528 2748330 81743 := head_ok invOK h1_5040101020100
theorem G1_5040101020100 : ∀ r < 5760, RingOK PR1_5040101020100 3945 3111 U1_5040101020100 r := rings_all (rings_cat (Hd1_5040101020100.rows (lo := 0) (n := 717) (by decide) g1_5040101020100_0) (rings_cat (Hd1_5040101020100.rows (lo := 717) (n := 2978) (by decide) g1_5040101020100_717) (Hd1_5040101020100.rows (lo := 3695) (n := 2065) (by decide) g1_5040101020100_3695)))
theorem d1_5040101020100 : Dead 769 451 (fun k => 1 ≤ k) p1_5040101020100 := dead_of (by decide) (closed_of Hd1_5040101020100 G1_5040101020100 (Hd1_5040101020100.right (by decide) (by decide) r1_5040101020100)) _ (fun k h => h) hT1
end K8
