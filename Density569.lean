import Graph569
import Repeat569_0
import Repeat569_1
import Exclusions569
import Stitch559
namespace Chart558
open Price558
set_option maxRecDepth 100000
theorem allForbidden569 (w : List Tile) (hw : w ∈ G569.cert.forbidden) (last : Bool) :
    ¬ Clean 16 ((program 5 (w.map Fin.val) last).flatMap expand) := by
  have eq : G569.cert.forbidden.map (List.map Fin.val) = [P5_0.word,P5_1.word,P5_2.word,P5_3.word,P5_4.word,P5_5.word,P5_6.word,P5_7.word,Repeat569_0.word,Repeat569_1.word] := by decide +kernel
  have hm := List.mem_map_of_mem (f := List.map Fin.val) hw
  rw [eq] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · rw [h0]; exact Ex5_0.local_exclusion last
  · rw [h1]; exact Ex5_1.local_exclusion last
  · rw [h2]; exact Ex5_2.local_exclusion last
  · rw [h3]; exact Ex5_3.local_exclusion last
  · rw [h4]; exact Ex5_4.local_exclusion last
  · rw [h5]; exact Ex5_5.local_exclusion last
  · rw [h6]; exact Ex5_6.local_exclusion last
  · rw [h7]; exact Ex5_7.local_exclusion last
  · rw [h8]; exact Repeat569_0.local_exclusion last
  · rw [h9]; exact Repeat569_1.local_exclusion last
theorem density569 (w : List Tile) (last : Bool)
    (h : Clean 16 ((program 5 (w.map Fin.val) last).flatMap expand)) :
    34*w.length ≤ 981*Price558.losses w+1060 := by
  apply G569.bound
  intro mid hm hi
  obtain ⟨p,s,hs⟩ := hi
  have split : w.map Fin.val = p.map Fin.val ++ mid.map Fin.val ++ s.map Fin.val := by
    rw [←hs]
    simp [List.map_append]
  obtain ⟨bit,hbit⟩ := clean_factor 16 5 _ _ _ _ last split h
  exact allForbidden569 mid hm bit hbit
#print axioms density569
end Chart558
namespace Stitch559
theorem transfer569 {m d k L : Int} (price : 34*m ≤ 981*d+1060)
    (chains : k ≤ 2*m+4) (len : L+d ≤ 29*k+25) :
    1962*L ≤ 56864*k+51306 := by
  have h := endpoint (a:=34) (b:=981) (C:=1060) (μ:=29) (F:=25)
    (by decide) (by decide) price chains len
  omega
end Stitch559
