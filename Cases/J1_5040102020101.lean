import Cases.Tgt
import Cases.E1_5040102020101_0
import Cases.E1_5040102020101_1
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_5040102020101 : Head 769 451 1 true p1_5040102020101 PR1_5040102020101 3910 2890 2221 U1_5040102020101 27 301 2678430 126242 := head_ok invOK h1_5040102020101
theorem G1_5040102020101 : ∀ r < 5760, RingOK PR1_5040102020101 3910 2890 U1_5040102020101 r := rings_all (rings_cat (Hd1_5040102020101.rows (lo := 0) (n := 1971) (by decide) g1_5040102020101_0) (Hd1_5040102020101.rows (lo := 1971) (n := 3789) (by decide) g1_5040102020101_1971))
theorem d1_5040102020101 : Dead 769 451 (fun k => 1 ≤ k) p1_5040102020101 := dead_of (by decide) (closed_of Hd1_5040102020101 G1_5040102020101 (Hd1_5040102020101.right (by decide) (by decide) r1_5040102020101)) _ (fun k h => h) hT1
end K8
