import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1173 : and (deadC 71 360 p1013 U1013 55 158) (and (deadC 71 360 p751 U751 30 2143) (and (deadC 71 360 p848 U848 48 2370) (and (deadC 71 360 p840 U840 106 3542) (and (deadC 71 360 p859 U859 111 4549) (and (deadC 71 360 p860 U860 111 4549) (and (deadC 71 360 p734 U734 180 519) (and (deadC 71 360 p823 U823 72 3236) (and (deadC 71 360 p779 U779 114 927) (and (deadC 71 360 p802 U802 114 927) (and (deadC 71 360 p780 U780 22 4463) (deadC 71 360 p803 U803 22 4463))))))))))) = true := by decide +kernel
theorem s1013 : deadC 71 360 p1013 U1013 55 158 = true := (and_t.mp ee1173).1
theorem s751 : deadC 71 360 p751 U751 30 2143 = true := (and_t.mp (and_t.mp ee1173).2).1
theorem s848 : deadC 71 360 p848 U848 48 2370 = true := (and_t.mp (and_t.mp (and_t.mp ee1173).2).2).1
theorem s840 : deadC 71 360 p840 U840 106 3542 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1173).2).2).2).1
theorem s859 : deadC 71 360 p859 U859 111 4549 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1173).2).2).2).2).1
theorem s860 : deadC 71 360 p860 U860 111 4549 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1173).2).2).2).2).2).1
theorem s734 : deadC 71 360 p734 U734 180 519 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1173).2).2).2).2).2).2).1
theorem s823 : deadC 71 360 p823 U823 72 3236 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1173).2).2).2).2).2).2).2).1
theorem s779 : deadC 71 360 p779 U779 114 927 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1173).2).2).2).2).2).2).2).2).1
theorem s802 : deadC 71 360 p802 U802 114 927 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1173).2).2).2).2).2).2).2).2).2).1
theorem s780 : deadC 71 360 p780 U780 22 4463 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1173).2).2).2).2).2).2).2).2).2).2).1
theorem s803 : deadC 71 360 p803 U803 22 4463 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1173).2).2).2).2).2).2).2).2).2).2).2
theorem ee668 : and (gapC PR581 1150 1102 U581 290 142) (leftC 71 PR314 1150 1068 U314 1068 [] 2147483647) = true := by decide +kernel
theorem g581_290 : gapC PR581 1150 1102 U581 290 142 = true := (and_t.mp ee668).1
theorem l314_0 : leftC 71 PR314 1150 1068 U314 1068 [] 2147483647 = true := (and_t.mp ee668).2
theorem ee881 : and (gapC PR218 1150 1137 U218 391 449) (rightsC 71 360 PR177 1150 1024 U177 111 2729 1448 [([], 4294967295)]) = true := by decide +kernel
theorem g218_391 : gapC PR218 1150 1137 U218 391 449 = true := (and_t.mp ee881).1
theorem r177_0 : rightsC 71 360 PR177 1150 1024 U177 111 2729 1448 [([], 4294967295)] = true := (and_t.mp ee881).2
theorem g258_0 : gapC PR258 1150 1139 U258 0 787 = true := by decide +kernel
theorem r215_1 : rightsC 71 360 PR215 1066 1065 U215 324 1335 386 [([27], 3623878655), ([], 4093640703)] = true := by decide +kernel
end N7
