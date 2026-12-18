import Exclusions558
import G5
import G6
set_option maxRecDepth 100000
namespace Chart558.Portfolio5
theorem words : Price558.G5.cert.forbidden.map (List.map Fin.val) =
    [Chart558.P5_0.word,Chart558.P5_1.word,Chart558.P5_2.word,Chart558.P5_3.word,Chart558.P5_4.word,Chart558.P5_5.word,Chart558.P5_6.word,Chart558.P5_7.word] := by decide +kernel
theorem forbidden_excluded (w : List Price558.Tile) (h : w ∈ Price558.G5.cert.forbidden) (last : Bool) :
    ¬ Clean 16 ((program 5 (w.map Fin.val) last).flatMap expand) := by
  have hm := List.mem_map_of_mem (f := List.map Fin.val) h
  rw [words] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h0|h1|h2|h3|h4|h5|h6|h7
  · rw [h0]; exact Chart558.Ex5_0.local_exclusion last
  · rw [h1]; exact Chart558.Ex5_1.local_exclusion last
  · rw [h2]; exact Chart558.Ex5_2.local_exclusion last
  · rw [h3]; exact Chart558.Ex5_3.local_exclusion last
  · rw [h4]; exact Chart558.Ex5_4.local_exclusion last
  · rw [h5]; exact Chart558.Ex5_5.local_exclusion last
  · rw [h6]; exact Chart558.Ex5_6.local_exclusion last
  · rw [h7]; exact Chart558.Ex5_7.local_exclusion last
#print axioms forbidden_excluded
end Chart558.Portfolio5
namespace Chart558.Portfolio6
theorem words : Price558.G6.cert.forbidden.map (List.map Fin.val) =
    [Chart558.P6_0.word,Chart558.P6_1.word,Chart558.P6_2.word,Chart558.P6_3.word,Chart558.P6_4.word,Chart558.P6_5.word,Chart558.P6_6.word,Chart558.P6_7.word,Chart558.P6_8.word] := by decide +kernel
theorem forbidden_excluded (w : List Price558.Tile) (h : w ∈ Price558.G6.cert.forbidden) (last : Bool) :
    ¬ Clean 19 ((program 6 (w.map Fin.val) last).flatMap expand) := by
  have hm := List.mem_map_of_mem (f := List.map Fin.val) h
  rw [words] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h0|h1|h2|h3|h4|h5|h6|h7|h8
  · rw [h0]; exact Chart558.Ex6_0.local_exclusion last
  · rw [h1]; exact Chart558.Ex6_1.local_exclusion last
  · rw [h2]; exact Chart558.Ex6_2.local_exclusion last
  · rw [h3]; exact Chart558.Ex6_3.local_exclusion last
  · rw [h4]; exact Chart558.Ex6_4.local_exclusion last
  · rw [h5]; exact Chart558.Ex6_5.local_exclusion last
  · rw [h6]; exact Chart558.Ex6_6.local_exclusion last
  · rw [h7]; exact Chart558.Ex6_7.local_exclusion last
  · rw [h8]; exact Chart558.Ex6_8.local_exclusion last
#print axioms forbidden_excluded
end Chart558.Portfolio6
