import GapN13.PairDat
import GapN13.Dat

/-! Generated. The letters other than perfect and short sections. -/

namespace SuperpermLowerBounds.Tropic.GapA.GapN13

theorem start_ok : startB params potT.get off = true := by decide +kernel

theorem std0 : stdLB params potT.get off lcs 0 = true := by decide +kernel

theorem std1 : stdLB params potT.get off lcs 1 = true := by decide +kernel

theorem std2 : stdLB params potT.get off lcs 2 = true := by decide +kernel

theorem std3 : stdLB params potT.get off lcs 3 = true := by decide +kernel

theorem std4 : stdLB params potT.get off lcs 4 = true := by decide +kernel

theorem std5 : stdLB params potT.get off lcs 5 = true := by decide +kernel

theorem std6 : stdLB params potT.get off lcs 6 = true := by decide +kernel

theorem std7 : stdLB params potT.get off lcs 7 = true := by decide +kernel

theorem std8 : stdLB params potT.get off lcs 8 = true := by decide +kernel

theorem std9 : stdLB params potT.get off lcs 9 = true := by decide +kernel

theorem row0 : rowLB params potT.get off lcs 0 = true := by decide +kernel

theorem row1 : rowLB params potT.get off lcs 1 = true := by decide +kernel

theorem row2 : rowLB params potT.get off lcs 2 = true := by decide +kernel

theorem row3 : rowLB params potT.get off lcs 3 = true := by decide +kernel

theorem row4 : rowLB params potT.get off lcs 4 = true := by decide +kernel

theorem row5 : rowLB params potT.get off lcs 5 = true := by decide +kernel

theorem row6 : rowLB params potT.get off lcs 6 = true := by decide +kernel

theorem row7 : rowLB params potT.get off lcs 7 = true := by decide +kernel

theorem row8 : rowLB params potT.get off lcs 8 = true := by decide +kernel

theorem row9 : rowLB params potT.get off lcs 9 = true := by decide +kernel

theorem row10 : rowLB params potT.get off lcs 10 = true := by decide +kernel

theorem pairs : PairFacts params (potF potT.get off) := by
  refine pairFacts_of (cs := lcs) (by decide) (by decide) start_ok (fun m hm => ?_) (fun m hm => ?_) (by decide) (by decide)
  · change m < 13 - 3 at hm
    interval_cases m
    · exact std0
    · exact std1
    · exact std2
    · exact std3
    · exact std4
    · exact std5
    · exact std6
    · exact std7
    · exact std8
    · exact std9
  · change m < 13 - 2 at hm
    interval_cases m
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10

end SuperpermLowerBounds.Tropic.GapA.GapN13
