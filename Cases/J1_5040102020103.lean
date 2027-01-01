import Cases.Tgt
import Cases.E1_5040102020103_0
import Cases.E1_5040102020103_1
import Cases.E1_5040102020103_2
import Cases.E1_5040102020103_3
import Cases.E1_5040102020103_4
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_5040102020103 : Head 769 451 1 true p1_5040102020103 PR1_5040102020103 3230 2404 1141 U1_5040102020103 1380 304 2301040 15186 := head_ok invOK h1_5040102020103
theorem G1_5040102020103 : ∀ r < 5760, RingOK PR1_5040102020103 3230 2404 U1_5040102020103 r := rings_all (rings_cat (Hd1_5040102020103.rows (lo := 0) (n := 397) (by decide) g1_5040102020103_0) (rings_cat (Hd1_5040102020103.rows (lo := 397) (n := 866) (by decide) g1_5040102020103_397) (rings_cat (Hd1_5040102020103.rows (lo := 1263) (n := 1732) (by decide) g1_5040102020103_1263) (rings_cat (Hd1_5040102020103.rows (lo := 2995) (n := 1938) (by decide) g1_5040102020103_2995) (Hd1_5040102020103.rows (lo := 4933) (n := 827) (by decide) g1_5040102020103_4933)))))
theorem d1_5040102020103 : Dead 769 451 (fun k => 1 ≤ k) p1_5040102020103 := dead_of (by decide) (closed_of Hd1_5040102020103 G1_5040102020103 (Hd1_5040102020103.split tr1_5040102020103 tf1_5040102020103 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_5040102020103_0) (fa_cat (List.all_eq_true.mp r1_5040102020103_1) (List.all_eq_true.mp r1_5040102020103_2))))) _ (fun k h => h) hT1
end K8
