import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee32 : and (gapC PR96 1150 1075 U96 0 653) (and (headC 136 71 1 true p182 PR182 1150 1107 0 U182 119 1116 132982 2676) (and (headC 136 71 1 true p183 PR183 1066 1033 0 U183 48 2336 122603 3153) (and (headC 136 71 1 true p184 PR184 1150 1011 0 U184 169 390 132517 1895) (and (headC 136 71 1 true p192 PR192 1150 1125 0 U192 190 3939 132588 3088) (and (headC 136 71 1 true p194 PR194 1150 1054 0 U194 190 391 133849 1756) (and (headC 136 71 1 true p197 PR197 1150 1086 0 U197 169 391 132471 2016) (and (headC 136 71 1 true p198 PR198 1150 1078 0 U198 211 4850 134658 2121) (and (headC 136 71 1 true p199 PR199 1150 1118 0 U199 111 1450 136352 2767) (and (headC 136 71 1 true p201 PR201 1150 1040 0 U201 119 4022 133790 1801) (and (headC 136 71 1 true p204 PR204 1150 983 0 U204 98 4022 131654 2730) (headC 136 71 1 true p205 PR205 1150 1147 0 U205 140 1470 135082 1766))))))))))) = true := by decide +kernel
theorem g96_0 : gapC PR96 1150 1075 U96 0 653 = true := (and_t.mp ee32).1
theorem h182 : headC 136 71 1 true p182 PR182 1150 1107 0 U182 119 1116 132982 2676 = true := (and_t.mp (and_t.mp ee32).2).1
theorem h183 : headC 136 71 1 true p183 PR183 1066 1033 0 U183 48 2336 122603 3153 = true := (and_t.mp (and_t.mp (and_t.mp ee32).2).2).1
theorem h184 : headC 136 71 1 true p184 PR184 1150 1011 0 U184 169 390 132517 1895 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee32).2).2).2).1
theorem h192 : headC 136 71 1 true p192 PR192 1150 1125 0 U192 190 3939 132588 3088 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee32).2).2).2).2).1
theorem h194 : headC 136 71 1 true p194 PR194 1150 1054 0 U194 190 391 133849 1756 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee32).2).2).2).2).2).1
theorem h197 : headC 136 71 1 true p197 PR197 1150 1086 0 U197 169 391 132471 2016 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee32).2).2).2).2).2).2).1
theorem h198 : headC 136 71 1 true p198 PR198 1150 1078 0 U198 211 4850 134658 2121 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee32).2).2).2).2).2).2).2).1
theorem h199 : headC 136 71 1 true p199 PR199 1150 1118 0 U199 111 1450 136352 2767 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee32).2).2).2).2).2).2).2).2).1
theorem h201 : headC 136 71 1 true p201 PR201 1150 1040 0 U201 119 4022 133790 1801 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee32).2).2).2).2).2).2).2).2).2).1
theorem h204 : headC 136 71 1 true p204 PR204 1150 983 0 U204 98 4022 131654 2730 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee32).2).2).2).2).2).2).2).2).2).2).1
theorem h205 : headC 136 71 1 true p205 PR205 1150 1147 0 U205 140 1470 135082 1766 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee32).2).2).2).2).2).2).2).2).2).2).2
theorem ee645 : and (gapC PR612 1150 1224 U612 495 15) (rightsC 71 360 PR387 1150 1081 U387 140 2308 326 [([], 4294967295)]) = true := by decide +kernel
theorem g612_495 : gapC PR612 1150 1224 U612 495 15 = true := (and_t.mp ee645).1
theorem r387_0 : rightsC 71 360 PR387 1150 1081 U387 140 2308 326 [([], 4294967295)] = true := (and_t.mp ee645).2
theorem ee729 : and (smallC 136 71 360 1 true p434 [([], 4294967295)] PR434 1150 1086 0 U434 119 1854 133515 2122) (smallC 136 71 360 1 true p127 [([], 4294967295)] PR127 982 657 0 U127 180 902 99808 1996) = true := by decide +kernel
theorem s434 : smallC 136 71 360 1 true p434 [([], 4294967295)] PR434 1150 1086 0 U434 119 1854 133515 2122 = true := (and_t.mp ee729).1
theorem s127 : smallC 136 71 360 1 true p127 [([], 4294967295)] PR127 982 657 0 U127 180 902 99808 1996 = true := (and_t.mp ee729).2
theorem g229_257 : gapC PR229 1150 1082 U229 257 181 = true := by decide +kernel
theorem s432 : smallC 136 71 360 1 true p432 [([], 4294967295)] PR432 1150 1079 0 U432 98 3362 133095 1385 = true := by decide +kernel
end N7
