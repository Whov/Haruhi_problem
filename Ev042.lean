import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1147 : and (deadC 71 360 p1032 U1032 90 4889) (and (deadC 71 360 p667 U667 11 823) (and (deadC 71 360 p666 U666 11 823) (and (deadC 71 360 p617 U617 27 4703) (and (deadC 71 360 p1041 U1041 214 4415) (and (deadC 71 360 p1048 U1048 214 4415) (and (deadC 71 360 p641 U641 1 54) (and (deadC 71 360 p906 U906 170 3119) (and (deadC 71 360 p950 U950 170 3119) (and (deadC 71 360 p986 U986 170 3119) (and (deadC 71 360 p1022 U1022 170 3119) (deadC 71 360 p824 U824 182 3076))))))))))) = true := by decide +kernel
theorem s1032 : deadC 71 360 p1032 U1032 90 4889 = true := (and_t.mp ee1147).1
theorem s667 : deadC 71 360 p667 U667 11 823 = true := (and_t.mp (and_t.mp ee1147).2).1
theorem s666 : deadC 71 360 p666 U666 11 823 = true := (and_t.mp (and_t.mp (and_t.mp ee1147).2).2).1
theorem s617 : deadC 71 360 p617 U617 27 4703 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1147).2).2).2).1
theorem s1041 : deadC 71 360 p1041 U1041 214 4415 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1147).2).2).2).2).1
theorem s1048 : deadC 71 360 p1048 U1048 214 4415 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1147).2).2).2).2).2).1
theorem s641 : deadC 71 360 p641 U641 1 54 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1147).2).2).2).2).2).2).1
theorem s906 : deadC 71 360 p906 U906 170 3119 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1147).2).2).2).2).2).2).2).1
theorem s950 : deadC 71 360 p950 U950 170 3119 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1147).2).2).2).2).2).2).2).2).1
theorem s986 : deadC 71 360 p986 U986 170 3119 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1147).2).2).2).2).2).2).2).2).2).1
theorem s1022 : deadC 71 360 p1022 U1022 170 3119 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1147).2).2).2).2).2).2).2).2).2).2).1
theorem s824 : deadC 71 360 p824 U824 182 3076 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1147).2).2).2).2).2).2).2).2).2).2).2
theorem ee473 : and (rightsC 71 360 PR303 1150 1149 U303 253 1765 288 [([26], 4294967295)]) (gapC PR356 1150 982 U356 797 43) = true := by decide +kernel
theorem r303_0 : rightsC 71 360 PR303 1150 1149 U303 253 1765 288 [([26], 4294967295)] = true := (and_t.mp ee473).1
theorem g356_797 : gapC PR356 1150 982 U356 797 43 = true := (and_t.mp ee473).2
theorem ee1098 : and (gapC PR419 1150 1133 U419 492 348) (rightsC 71 360 PR455 1150 1106 U455 211 2534 3986 [([], 4294967295)]) = true := by decide +kernel
theorem g419_492 : gapC PR419 1150 1133 U419 492 348 = true := (and_t.mp ee1098).1
theorem r455_0 : rightsC 71 360 PR455 1150 1106 U455 211 2534 3986 [([], 4294967295)] = true := (and_t.mp ee1098).2
theorem g301_0 : gapC PR301 1150 1080 U301 0 641 = true := by decide +kernel
theorem g387_0 : gapC PR387 1150 1081 U387 0 534 = true := by decide +kernel
end N7
