import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee53 : and (gapC PR36 1150 981 U36 0 665) (and (headC 136 71 1 true p534 PR534 1150 939 0 U534 190 1742 133087 2403) (and (headC 136 71 1 true p539 PR539 1150 1052 0 U539 182 4697 137117 1936) (and (headC 136 71 1 true p543 PR543 1150 1058 0 U543 182 968 137559 1500) (and (headC 136 71 1 true p544 PR544 1150 1009 0 U544 140 3974 134720 1990) (and (headC 136 71 1 true p546 PR546 1150 1007 0 U546 111 4610 135957 3051) (and (headC 136 71 1 true p547 PR547 1150 1008 0 U547 111 3890 135706 3303) (and (headC 136 71 1 true p548 PR548 1150 1080 0 U548 161 3972 135654 2277) (and (headC 136 71 1 true p549 PR549 1150 1037 0 U549 232 3674 134785 3103) (and (headC 136 71 1 true p551 PR551 1150 1016 0 U551 182 3182 136226 2791) (and (headC 136 71 1 true p552 PR552 1150 980 0 U552 190 312 133422 2109) (headC 136 71 1 true p560 PR560 1150 1149 0 U560 324 1200 137693 1457))))))))))) = true := by decide +kernel
theorem g36_0 : gapC PR36 1150 981 U36 0 665 = true := (and_t.mp ee53).1
theorem h534 : headC 136 71 1 true p534 PR534 1150 939 0 U534 190 1742 133087 2403 = true := (and_t.mp (and_t.mp ee53).2).1
theorem h539 : headC 136 71 1 true p539 PR539 1150 1052 0 U539 182 4697 137117 1936 = true := (and_t.mp (and_t.mp (and_t.mp ee53).2).2).1
theorem h543 : headC 136 71 1 true p543 PR543 1150 1058 0 U543 182 968 137559 1500 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee53).2).2).2).1
theorem h544 : headC 136 71 1 true p544 PR544 1150 1009 0 U544 140 3974 134720 1990 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee53).2).2).2).2).1
theorem h546 : headC 136 71 1 true p546 PR546 1150 1007 0 U546 111 4610 135957 3051 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee53).2).2).2).2).2).1
theorem h547 : headC 136 71 1 true p547 PR547 1150 1008 0 U547 111 3890 135706 3303 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee53).2).2).2).2).2).2).1
theorem h548 : headC 136 71 1 true p548 PR548 1150 1080 0 U548 161 3972 135654 2277 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee53).2).2).2).2).2).2).2).1
theorem h549 : headC 136 71 1 true p549 PR549 1150 1037 0 U549 232 3674 134785 3103 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee53).2).2).2).2).2).2).2).2).1
theorem h551 : headC 136 71 1 true p551 PR551 1150 1016 0 U551 182 3182 136226 2791 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee53).2).2).2).2).2).2).2).2).2).1
theorem h552 : headC 136 71 1 true p552 PR552 1150 980 0 U552 190 312 133422 2109 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee53).2).2).2).2).2).2).2).2).2).2).1
theorem h560 : headC 136 71 1 true p560 PR560 1150 1149 0 U560 324 1200 137693 1457 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee53).2).2).2).2).2).2).2).2).2).2).2
theorem ee513 : and (gapC PR300 1150 1143 U300 317 175) (leftC 71 PR146 1150 1064 U146 1046 [] 2147483647) = true := by decide +kernel
theorem g300_317 : gapC PR300 1150 1143 U300 317 175 = true := (and_t.mp ee513).1
theorem l146_0 : leftC 71 PR146 1150 1064 U146 1046 [] 2147483647 = true := (and_t.mp ee513).2
theorem ee929 : and (gapC PR467 1150 1149 U467 582 258) (gapC PR314 1150 1068 U314 537 303) = true := by decide +kernel
theorem g467_582 : gapC PR467 1150 1149 U467 582 258 = true := (and_t.mp ee929).1
theorem g314_537 : gapC PR314 1150 1068 U314 537 303 = true := (and_t.mp ee929).2
theorem g533_159 : gapC PR533 1150 1066 U533 159 180 = true := by decide +kernel
theorem s445 : smallC 136 71 360 1 true p445 [([], 4294967295)] PR445 1150 1038 0 U445 169 366 132663 1776 = true := by decide +kernel
end N7
