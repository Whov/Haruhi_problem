import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee549 : and (rightsC 71 360 PR213 1150 1084 U213 119 1966 4022 [([], 4294967295)]) (leftC 71 PR433 1150 1065 U433 1065 [] 2147483647) = true := by decide +kernel
theorem r213_0 : rightsC 71 360 PR213 1150 1084 U213 119 1966 4022 [([], 4294967295)] = true := (and_t.mp ee549).1
theorem l433_0 : leftC 71 PR433 1150 1065 U433 1065 [] 2147483647 = true := (and_t.mp ee549).2
theorem ee542 : and (gapC PR533 1150 1066 U533 339 221) (leftC 71 PR209 1150 1106 U209 1106 [] 2147483647) = true := by decide +kernel
theorem g533_339 : gapC PR533 1150 1066 U533 339 221 = true := (and_t.mp ee542).1
theorem l209_0 : leftC 71 PR209 1150 1106 U209 1106 [] 2147483647 = true := (and_t.mp ee542).2
theorem ee687 : and (gapC PR560 1150 1149 U560 386 24) (gapC PR75 1150 1149 U75 805 35) = true := by decide +kernel
theorem g560_386 : gapC PR560 1150 1149 U560 386 24 = true := (and_t.mp ee687).1
theorem g75_805 : gapC PR75 1150 1149 U75 805 35 = true := (and_t.mp ee687).2
theorem ee896 : and (gapC PR570 1150 1149 U570 78 50) (smallC 136 71 360 1 true p439 [([], 4294967295)] PR439 1150 937 0 U439 185 3408 125563 1875) = true := by decide +kernel
theorem g570_78 : gapC PR570 1150 1149 U570 78 50 = true := (and_t.mp ee896).1
theorem s439 : smallC 136 71 360 1 true p439 [([], 4294967295)] PR439 1150 937 0 U439 185 3408 125563 1875 = true := (and_t.mp ee896).2
theorem g570_495 : gapC PR570 1150 1149 U570 495 46 = true := by decide +kernel
end N7
