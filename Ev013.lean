import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee38 : and (gapC PR293 1090 1085 U293 494 305) (and (headC 136 71 1 true p265 PR265 1150 1002 0 U265 161 1614 135155 2698) (and (headC 136 71 1 true p269 PR269 1150 1125 0 U269 161 1584 136008 1968) (and (headC 136 71 1 true p270 PR270 1150 1059 0 U270 119 518 133322 2288) (and (headC 136 71 1 true p271 PR271 1150 1066 0 U271 211 888 134960 1807) (and (headC 136 71 1 true p272 PR272 1150 1091 0 U272 190 564 130968 4674) (and (headC 136 71 1 true p273 PR273 1150 1059 0 U273 111 3276 136683 2377) (and (headC 136 71 1 true p274 PR274 1150 1115 0 U274 182 3078 136410 2706) (and (headC 136 71 1 true p275 PR275 1150 1071 0 U275 161 1614 135297 2625) (and (headC 136 71 1 true p276 PR276 1150 1059 0 U276 111 2166 135896 3164) (and (headC 136 71 1 true p278 PR278 1150 1116 0 U278 182 4989 136954 2163) (headC 136 71 1 true p282 PR282 1150 1115 0 U282 111 4548 136918 2198))))))))))) = true := by decide +kernel
theorem g293_494 : gapC PR293 1090 1085 U293 494 305 = true := (and_t.mp ee38).1
theorem h265 : headC 136 71 1 true p265 PR265 1150 1002 0 U265 161 1614 135155 2698 = true := (and_t.mp (and_t.mp ee38).2).1
theorem h269 : headC 136 71 1 true p269 PR269 1150 1125 0 U269 161 1584 136008 1968 = true := (and_t.mp (and_t.mp (and_t.mp ee38).2).2).1
theorem h270 : headC 136 71 1 true p270 PR270 1150 1059 0 U270 119 518 133322 2288 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee38).2).2).2).1
theorem h271 : headC 136 71 1 true p271 PR271 1150 1066 0 U271 211 888 134960 1807 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee38).2).2).2).2).1
theorem h272 : headC 136 71 1 true p272 PR272 1150 1091 0 U272 190 564 130968 4674 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee38).2).2).2).2).2).1
theorem h273 : headC 136 71 1 true p273 PR273 1150 1059 0 U273 111 3276 136683 2377 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee38).2).2).2).2).2).2).1
theorem h274 : headC 136 71 1 true p274 PR274 1150 1115 0 U274 182 3078 136410 2706 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee38).2).2).2).2).2).2).2).1
theorem h275 : headC 136 71 1 true p275 PR275 1150 1071 0 U275 161 1614 135297 2625 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee38).2).2).2).2).2).2).2).2).1
theorem h276 : headC 136 71 1 true p276 PR276 1150 1059 0 U276 111 2166 135896 3164 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee38).2).2).2).2).2).2).2).2).2).1
theorem h278 : headC 136 71 1 true p278 PR278 1150 1116 0 U278 182 4989 136954 2163 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee38).2).2).2).2).2).2).2).2).2).2).1
theorem h282 : headC 136 71 1 true p282 PR282 1150 1115 0 U282 111 4548 136918 2198 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee38).2).2).2).2).2).2).2).2).2).2).2
theorem ee641 : and (gapC PR154 1150 976 U154 0 840) (smallC 136 71 360 1 true p234 [([], 4294967295)] PR234 1150 1021 0 U234 367 3993 109308 964) = true := by decide +kernel
theorem g154_0 : gapC PR154 1150 976 U154 0 840 = true := (and_t.mp ee641).1
theorem s234 : smallC 136 71 360 1 true p234 [([], 4294967295)] PR234 1150 1021 0 U234 367 3993 109308 964 = true := (and_t.mp ee641).2
theorem ee583 : and (gapC PR612 1150 1224 U612 242 10) (gapC PR254 1150 1020 U254 684 156) = true := by decide +kernel
theorem g612_242 : gapC PR612 1150 1224 U612 242 10 = true := (and_t.mp ee583).1
theorem g254_684 : gapC PR254 1150 1020 U254 684 156 = true := (and_t.mp ee583).2
theorem g395_270 : gapC PR395 1090 1019 U395 270 190 = true := by decide +kernel
theorem s93 : smallC 136 71 360 1 true p93 [([], 4294967295)] PR93 1150 984 0 U93 98 1056 132095 2290 = true := by decide +kernel
end N7
