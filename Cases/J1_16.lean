import Cases.Tgt
import Cases.E1_16_0
import Cases.E1_16_1
import Cases.E1_16_2
import Cases.E1_16_3
import Cases.E1_16_4
import Cases.E1_16_5
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_16 : Head 769 451 1 true p1_16 PR1_16 4000 2979 0 U1_16 188 4451 2913600 49380 := head_ok invOK h1_16
theorem G1_16 : ∀ r < 5760, RingOK PR1_16 4000 2979 U1_16 r := rings_all (rings_cat (Hd1_16.rows (lo := 0) (n := 207) (by decide) g1_16_0) (rings_cat (Hd1_16.rows (lo := 207) (n := 220) (by decide) g1_16_207) (rings_cat (Hd1_16.rows (lo := 427) (n := 252) (by decide) g1_16_427) (rings_cat (Hd1_16.rows (lo := 679) (n := 777) (by decide) g1_16_679) (rings_cat (Hd1_16.rows (lo := 1456) (n := 1069) (by decide) g1_16_1456) (rings_cat (Hd1_16.rows (lo := 2525) (n := 944) (by decide) g1_16_2525) (rings_cat (Hd1_16.rows (lo := 3469) (n := 1153) (by decide) g1_16_3469) (rings_cat (Hd1_16.rows (lo := 4622) (n := 1047) (by decide) g1_16_4622) (Hd1_16.rows (lo := 5669) (n := 91) (by decide) g1_16_5669)))))))))
theorem d1_16 : Dead 769 451 (fun k => 1 ≤ k) p1_16 := dead_of (by decide) (closed_of Hd1_16 G1_16 (Hd1_16.right (by decide) (by decide) r1_16)) _ (fun k h => h) hT1
end K8
