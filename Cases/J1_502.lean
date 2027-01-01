import Cases.Tgt
import Cases.E1_502_0
import Cases.E1_502_1
import Cases.E1_502_2
import Cases.E1_502_3
import Cases.E1_502_4
set_option maxRecDepth 1000000
set_option Elab.async false
namespace K8
theorem Hd1_502 : Head 769 451 1 true p1_502 PR1_502 4000 3044 2043 U1_502 537 1727 2897400 51688 := head_ok invOK h1_502
theorem G1_502 : ∀ r < 5760, RingOK PR1_502 4000 3044 U1_502 r := rings_all (rings_cat (Hd1_502.rows (lo := 0) (n := 415) (by decide) g1_502_0) (rings_cat (Hd1_502.rows (lo := 415) (n := 607) (by decide) g1_502_415) (rings_cat (Hd1_502.rows (lo := 1022) (n := 1303) (by decide) g1_502_1022) (rings_cat (Hd1_502.rows (lo := 2325) (n := 1625) (by decide) g1_502_2325) (rings_cat (Hd1_502.rows (lo := 3950) (n := 1576) (by decide) g1_502_3950) (Hd1_502.rows (lo := 5526) (n := 234) (by decide) g1_502_5526))))))
theorem d1_502 : Dead 769 451 (fun k => 1 ≤ k) p1_502 := dead_of (by decide) (closed_of Hd1_502 G1_502 (Hd1_502.split tr1_502 tf1_502 (by decide) (by decide) (fa_cat (List.all_eq_true.mp r1_502_0) (fa_cat (List.all_eq_true.mp r1_502_1) (List.all_eq_true.mp r1_502_2))))) _ (fun k h => h) hT1
end K8
