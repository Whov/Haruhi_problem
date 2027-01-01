import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee662 : and (gapC PR386 1150 988 U386 0 840) (gapC PR250 1150 1094 U250 780 60) = true := by decide +kernel
theorem g386_0 : gapC PR386 1150 988 U386 0 840 = true := (and_t.mp ee662).1
theorem g250_780 : gapC PR250 1150 1094 U250 780 60 = true := (and_t.mp ee662).2
theorem ee858 : and (smallC 136 71 360 1 true p427 [([], 4294967295)] PR427 1066 935 0 U427 85 744 119060 1268) (rightsC 71 360 PR252 1150 1091 U252 111 2528 1448 [([], 4294967295)]) = true := by decide +kernel
theorem s427 : smallC 136 71 360 1 true p427 [([], 4294967295)] PR427 1066 935 0 U427 85 744 119060 1268 = true := (and_t.mp ee858).1
theorem r252_0 : rightsC 71 360 PR252 1150 1091 U252 111 2528 1448 [([], 4294967295)] = true := (and_t.mp ee858).2
theorem ee680 : and (gapC PR352 1150 1149 U352 434 406) (leftC 71 PR482 1150 1029 U482 1029 [] 2147483647) = true := by decide +kernel
theorem g352_434 : gapC PR352 1150 1149 U352 434 406 = true := (and_t.mp ee680).1
theorem l482_0 : leftC 71 PR482 1150 1029 U482 1029 [] 2147483647 = true := (and_t.mp ee680).2
theorem ee512 : and (gapC PR560 1150 1149 U560 434 52) (leftC 71 PR385 1150 1148 U385 1148 [] 2147483647) = true := by decide +kernel
theorem g560_434 : gapC PR560 1150 1149 U560 434 52 = true := (and_t.mp ee512).1
theorem l385_0 : leftC 71 PR385 1150 1148 U385 1148 [] 2147483647 = true := (and_t.mp ee512).2
theorem g271_0 : gapC PR271 1150 1066 U271 0 386 = true := by decide +kernel
end N7
