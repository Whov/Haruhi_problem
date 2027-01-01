import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee43 : and (gapC PR356 1150 982 U356 0 797) (and (headC 136 71 1 true p370 PR370 1150 1127 0 U370 161 804 136212 1766) (and (headC 136 71 1 true p373 PR373 1150 1149 0 U373 182 1046 137566 1584) (and (headC 136 71 1 true p376 PR376 1150 987 0 U376 211 1278 134700 1988) (and (headC 136 71 1 true p379 PR379 1150 1077 0 U379 140 804 134760 2018) (and (headC 136 71 1 true p384 PR384 1150 1087 0 U384 161 326 135890 2048) (and (headC 136 71 1 true p385 PR385 1150 1148 0 U385 140 326 135013 1836) (and (headC 136 71 1 true p386 PR386 1150 988 0 U386 140 84 134670 2019) (and (headC 136 71 1 true p387 PR387 1150 1081 0 U387 140 326 134474 2308) (and (headC 136 71 1 true p388 PR388 1150 1124 0 U388 161 327 135945 2030) (and (headC 136 71 1 true p391 PR391 1150 1051 0 U391 161 327 135913 1989) (headC 136 71 1 true p393 PR393 1150 1090 0 U393 90 1760 135693 2248))))))))))) = true := by decide +kernel
theorem g356_0 : gapC PR356 1150 982 U356 0 797 = true := (and_t.mp ee43).1
theorem h370 : headC 136 71 1 true p370 PR370 1150 1127 0 U370 161 804 136212 1766 = true := (and_t.mp (and_t.mp ee43).2).1
theorem h373 : headC 136 71 1 true p373 PR373 1150 1149 0 U373 182 1046 137566 1584 = true := (and_t.mp (and_t.mp (and_t.mp ee43).2).2).1
theorem h376 : headC 136 71 1 true p376 PR376 1150 987 0 U376 211 1278 134700 1988 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee43).2).2).2).1
theorem h379 : headC 136 71 1 true p379 PR379 1150 1077 0 U379 140 804 134760 2018 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee43).2).2).2).2).1
theorem h384 : headC 136 71 1 true p384 PR384 1150 1087 0 U384 161 326 135890 2048 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee43).2).2).2).2).2).1
theorem h385 : headC 136 71 1 true p385 PR385 1150 1148 0 U385 140 326 135013 1836 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee43).2).2).2).2).2).2).1
theorem h386 : headC 136 71 1 true p386 PR386 1150 988 0 U386 140 84 134670 2019 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee43).2).2).2).2).2).2).2).1
theorem h387 : headC 136 71 1 true p387 PR387 1150 1081 0 U387 140 326 134474 2308 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee43).2).2).2).2).2).2).2).2).1
theorem h388 : headC 136 71 1 true p388 PR388 1150 1124 0 U388 161 327 135945 2030 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee43).2).2).2).2).2).2).2).2).2).1
theorem h391 : headC 136 71 1 true p391 PR391 1150 1051 0 U391 161 327 135913 1989 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee43).2).2).2).2).2).2).2).2).2).2).1
theorem h393 : headC 136 71 1 true p393 PR393 1150 1090 0 U393 90 1760 135693 2248 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee43).2).2).2).2).2).2).2).2).2).2).2
theorem ee722 : and (rightsC 71 360 PR217 1150 1149 U217 111 1159 1250 [([23], 4294967295), ([5], 3758096383)]) (smallC 136 71 360 1 true p126 [([], 4294967295)] PR126 1150 774 2 U126 201 896 117190 3187) = true := by decide +kernel
theorem r217_2 : rightsC 71 360 PR217 1150 1149 U217 111 1159 1250 [([23], 4294967295), ([5], 3758096383)] = true := (and_t.mp ee722).1
theorem s126 : smallC 136 71 360 1 true p126 [([], 4294967295)] PR126 1150 774 2 U126 201 896 117190 3187 = true := (and_t.mp ee722).2
theorem ee876 : and (smallC 136 71 360 1 true p357 [([], 4294967295)] PR357 1150 972 0 U357 182 1047 135940 3033) (gapC PR11 1150 1111 U11 704 136) = true := by decide +kernel
theorem s357 : smallC 136 71 360 1 true p357 [([], 4294967295)] PR357 1150 972 0 U357 182 1047 135940 3033 = true := (and_t.mp ee876).1
theorem g11_704 : gapC PR11 1150 1111 U11 704 136 = true := (and_t.mp ee876).2
theorem g482_270 : gapC PR482 1150 1029 U482 270 350 = true := by decide +kernel
theorem g217_168 : gapC PR217 1150 1149 U217 168 102 = true := by decide +kernel
end N7
