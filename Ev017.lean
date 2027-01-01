import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee42 : and (gapC PR403 1150 1026 U403 0 428) (and (headC 136 71 1 true p338 PR338 1150 987 0 U338 190 1278 133235 2303) (and (headC 136 71 1 true p339 PR339 1150 1031 0 U339 140 804 135014 1718) (and (headC 136 71 1 true p348 PR348 1150 1073 0 U348 161 804 136301 1623) (and (headC 136 71 1 true p349 PR349 1150 1075 0 U349 211 1281 134764 2012) (and (headC 136 71 1 true p352 PR352 1150 1149 0 U352 219 2570 130657 2743) (and (headC 136 71 1 true p356 PR356 1150 982 0 U356 190 1278 133015 2518) (and (headC 136 71 1 true p362 PR362 982 944 0 U362 90 1764 115272 2531) (and (headC 136 71 1 true p363 PR363 1150 1149 0 U363 374 2 136851 1149) (and (headC 136 71 1 true p364 PR364 1150 1147 0 U364 182 2652 138132 1016) (and (headC 136 71 1 true p365 PR365 1150 1096 0 U365 111 1754 138185 912) (headC 136 71 1 true p366 PR366 1150 1017 0 U366 40 876 135936 3082))))))))))) = true := by decide +kernel
theorem g403_0 : gapC PR403 1150 1026 U403 0 428 = true := (and_t.mp ee42).1
theorem h338 : headC 136 71 1 true p338 PR338 1150 987 0 U338 190 1278 133235 2303 = true := (and_t.mp (and_t.mp ee42).2).1
theorem h339 : headC 136 71 1 true p339 PR339 1150 1031 0 U339 140 804 135014 1718 = true := (and_t.mp (and_t.mp (and_t.mp ee42).2).2).1
theorem h348 : headC 136 71 1 true p348 PR348 1150 1073 0 U348 161 804 136301 1623 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee42).2).2).2).1
theorem h349 : headC 136 71 1 true p349 PR349 1150 1075 0 U349 211 1281 134764 2012 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee42).2).2).2).2).1
theorem h352 : headC 136 71 1 true p352 PR352 1150 1149 0 U352 219 2570 130657 2743 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee42).2).2).2).2).2).1
theorem h356 : headC 136 71 1 true p356 PR356 1150 982 0 U356 190 1278 133015 2518 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee42).2).2).2).2).2).2).1
theorem h362 : headC 136 71 1 true p362 PR362 982 944 0 U362 90 1764 115272 2531 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee42).2).2).2).2).2).2).2).1
theorem h363 : headC 136 71 1 true p363 PR363 1150 1149 0 U363 374 2 136851 1149 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee42).2).2).2).2).2).2).2).2).1
theorem h364 : headC 136 71 1 true p364 PR364 1150 1147 0 U364 182 2652 138132 1016 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee42).2).2).2).2).2).2).2).2).2).1
theorem h365 : headC 136 71 1 true p365 PR365 1150 1096 0 U365 111 1754 138185 912 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee42).2).2).2).2).2).2).2).2).2).2).1
theorem h366 : headC 136 71 1 true p366 PR366 1150 1017 0 U366 40 876 135936 3082 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee42).2).2).2).2).2).2).2).2).2).2).2
theorem ee823 : and (smallC 136 71 360 1 true p408 [([], 4294967295)] PR408 1150 944 0 U408 111 3547 135817 3128) (gapC PR499 1150 1020 U499 581 259) = true := by decide +kernel
theorem s408 : smallC 136 71 360 1 true p408 [([], 4294967295)] PR408 1150 944 0 U408 111 3547 135817 3128 = true := (and_t.mp ee823).1
theorem g499_581 : gapC PR499 1150 1020 U499 581 259 = true := (and_t.mp ee823).2
theorem ee806 : and (gapC PR523 1150 1087 U523 518 322) (gapC PR217 1150 1149 U217 772 68) = true := by decide +kernel
theorem g523_518 : gapC PR523 1150 1087 U523 518 322 = true := (and_t.mp ee806).1
theorem g217_772 : gapC PR217 1150 1149 U217 772 68 = true := (and_t.mp ee806).2
theorem g233_384 : gapC PR233 1150 1085 U233 384 449 = true := by decide +kernel
theorem g612_152_4_0 : gapP PR612 1150 1224 U612 152 4 [] 2147483647 = true := by decide +kernel
end N7
