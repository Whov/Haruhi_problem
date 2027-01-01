import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1170 : and (deadC 71 360 p816 U816 251 2679) (and (deadC 71 360 p957 U957 43 4241) (and (deadC 71 360 p993 U993 43 4241) (and (deadC 71 360 p633 U633 19 1318) (and (deadC 71 360 p635 U635 19 1318) (and (deadC 71 360 p918 U918 257 2786) (and (deadC 71 360 p857 U857 257 2667) (and (deadC 71 360 p767 U767 69 4547) (and (deadC 71 360 p670 U670 72 3358) (and (deadC 71 360 p679 U679 119 2679) (and (deadC 71 360 p685 U685 119 2679) (deadC 71 360 p662 U662 243 4342))))))))))) = true := by decide +kernel
theorem s816 : deadC 71 360 p816 U816 251 2679 = true := (and_t.mp ee1170).1
theorem s957 : deadC 71 360 p957 U957 43 4241 = true := (and_t.mp (and_t.mp ee1170).2).1
theorem s993 : deadC 71 360 p993 U993 43 4241 = true := (and_t.mp (and_t.mp (and_t.mp ee1170).2).2).1
theorem s633 : deadC 71 360 p633 U633 19 1318 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1170).2).2).2).1
theorem s635 : deadC 71 360 p635 U635 19 1318 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1170).2).2).2).2).1
theorem s918 : deadC 71 360 p918 U918 257 2786 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1170).2).2).2).2).2).1
theorem s857 : deadC 71 360 p857 U857 257 2667 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1170).2).2).2).2).2).2).1
theorem s767 : deadC 71 360 p767 U767 69 4547 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1170).2).2).2).2).2).2).2).1
theorem s670 : deadC 71 360 p670 U670 72 3358 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1170).2).2).2).2).2).2).2).2).1
theorem s679 : deadC 71 360 p679 U679 119 2679 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1170).2).2).2).2).2).2).2).2).2).1
theorem s685 : deadC 71 360 p685 U685 119 2679 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1170).2).2).2).2).2).2).2).2).2).2).1
theorem s662 : deadC 71 360 p662 U662 243 4342 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1170).2).2).2).2).2).2).2).2).2).2).2
theorem ee1042 : and (gapC PR242 1150 1134 U242 552 288) (smallC 136 71 360 1 true p553 [([], 4294967295)] PR553 1150 950 0 U553 140 1318 133596 3055) = true := by decide +kernel
theorem g242_552 : gapC PR242 1150 1134 U242 552 288 = true := (and_t.mp ee1042).1
theorem s553 : smallC 136 71 360 1 true p553 [([], 4294967295)] PR553 1150 950 0 U553 140 1318 133596 3055 = true := (and_t.mp ee1042).2
theorem ee867 : and (gapC PR145 1150 1066 U145 390 450) (gapC PR136 1150 1108 U136 709 131) = true := by decide +kernel
theorem g145_390 : gapC PR145 1150 1066 U145 390 450 = true := (and_t.mp ee867).1
theorem g136_709 : gapC PR136 1150 1108 U136 709 131 = true := (and_t.mp ee867).2
theorem g222_361 : gapC PR222 1150 1122 U222 361 52 = true := by decide +kernel
theorem g184_0 : gapC PR184 1150 1011 U184 0 840 = true := by decide +kernel
end N7
