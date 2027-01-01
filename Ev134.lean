import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee465 : and (gapC PR217 1150 1149 U217 366 80) (leftC 71 PR471 1150 1041 U471 1041 [] 2147483647) = true := by decide +kernel
theorem g217_366 : gapC PR217 1150 1149 U217 366 80 = true := (and_t.mp ee465).1
theorem l471_0 : leftC 71 PR471 1150 1041 U471 1041 [] 2147483647 = true := (and_t.mp ee465).2
theorem ee349 : and (gapC PR529 1150 1095 U529 0 612) (leftC 71 PR306 1150 1144 U306 1144 [] 2147483647) = true := by decide +kernel
theorem g529_0 : gapC PR529 1150 1095 U529 0 612 = true := (and_t.mp ee349).1
theorem l306_0 : leftC 71 PR306 1150 1144 U306 1144 [] 2147483647 = true := (and_t.mp ee349).2
theorem ee952 : and (smallC 136 71 360 1 true p359 [([], 4294967295)] PR359 1150 922 0 U359 211 1281 134454 2169) (smallC 136 71 360 1 true p151 [([], 4294967295)] PR151 1150 882 0 U151 219 1469 130074 3059) = true := by decide +kernel
theorem s359 : smallC 136 71 360 1 true p359 [([], 4294967295)] PR359 1150 922 0 U359 211 1281 134454 2169 = true := (and_t.mp ee952).1
theorem s151 : smallC 136 71 360 1 true p151 [([], 4294967295)] PR151 1150 882 0 U151 219 1469 130074 3059 = true := (and_t.mp ee952).2
theorem ee1121 : and (rightsC 71 360 PR303 1150 1149 U303 253 1765 288 [([], 4093640703)]) (smallC 136 71 360 1 true p510 [([], 4294967295)] PR510 1150 928 0 U510 106 2198 127700 3179) = true := by decide +kernel
theorem r303_3 : rightsC 71 360 PR303 1150 1149 U303 253 1765 288 [([], 4093640703)] = true := (and_t.mp ee1121).1
theorem s510 : smallC 136 71 360 1 true p510 [([], 4294967295)] PR510 1150 928 0 U510 106 2198 127700 3179 = true := (and_t.mp ee1121).2
theorem g513_0 : gapC PR513 1150 1078 U513 0 410 = true := by decide +kernel
theorem g560_486 : gapC PR560 1150 1149 U560 486 24 = true := by decide +kernel
end N7
