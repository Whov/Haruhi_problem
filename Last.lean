import Cv
import Jn00
import Jn01
import Jn02
import Jn03
import Jn04
import Jn05
import Jn06
import Jn07
import Jn08
import Jn09
import Jn10
import Jn11
import Jn12
import Jn13
import Jn14
import Jn15
import Jn16
import Jn17
import Jn18
import Jn19
import Jn20
import Jn21
import Jn22
import Jn23
import Jn24
import Jn25
import Jn26
import Jn27
import Cut
import AlmanacDefs
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem cover : covT 71 360 200 (lv0 ++ (lv1 ++ (lv2 ++ (lv3 ++ (lv4 ++ (lv5 ++ (lv6 ++ (lv7 ++ (lv8 ++ (lv9 ++ (lv10 ++ (lv11 ++ (lv12 ++ (lv13 ++ (lv14 ++ (lv15 ++ (lv16 ++ (lv17 ++ (lv18 ++ (lv19 ++ (lv20 ++ (lv21 ++ (lv22 ++ (lv23 ++ (lv24 ++ (lv25 ++ (lv26 ++ (lv27)))))))))))))))))))))))))))) = true := cv
theorem every : ∀ l ∈ (lv0 ++ (lv1 ++ (lv2 ++ (lv3 ++ (lv4 ++ (lv5 ++ (lv6 ++ (lv7 ++ (lv8 ++ (lv9 ++ (lv10 ++ (lv11 ++ (lv12 ++ (lv13 ++ (lv14 ++ (lv15 ++ (lv16 ++ (lv17 ++ (lv18 ++ (lv19 ++ (lv20 ++ (lv21 ++ (lv22 ++ (lv23 ++ (lv24 ++ (lv25 ++ (lv26 ++ (lv27)))))))))))))))))))))))))))), DeadM 136 71 (fun k => 1 ≤ k) l := (fa_cat jn0 (fa_cat jn1 (fa_cat jn2 (fa_cat jn3 (fa_cat jn4 (fa_cat jn5 (fa_cat jn6 (fa_cat jn7 (fa_cat jn8 (fa_cat jn9 (fa_cat jn10 (fa_cat jn11 (fa_cat jn12 (fa_cat jn13 (fa_cat jn14 (fa_cat jn15 (fa_cat jn16 (fa_cat jn17 (fa_cat jn18 (fa_cat jn19 (fa_cat jn20 (fa_cat jn21 (fa_cat jn22 (fa_cat jn23 (fa_cat jn24 (fa_cat jn25 (fa_cat jn26 jn27)))))))))))))))))))))))))))
theorem lower (w : List (Fin 7)) (h : SuperpermutationBounds.Covers w) : 5900 ≤ w.length :=
  bound (D := 15) (b := 71) (by decide) cover every (by norm_num) (by decide) (by norm_num) (by decide) w h
theorem almanac_lower : Almanac.LowerBoundAt 7 5900 := by
  intro w h
  apply lower w
  intro p hp hn
  obtain ⟨u, v, he⟩ := h p hn hp
  exact ⟨u, v, he.symm⟩
end N7
