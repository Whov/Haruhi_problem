import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee31 : and (gapC PR310 1150 1126 U310 0 387) (and (headC 136 71 1 true p164 PR164 1150 1097 0 U164 182 3074 136609 2489) (and (headC 136 71 1 true p166 PR166 1150 1147 0 U166 111 1638 136761 2387) (and (headC 136 71 1 true p167 PR167 1150 1037 0 U167 119 1116 134093 1495) (and (headC 136 71 1 true p168 PR168 1150 1007 0 U168 169 390 132509 1899) (and (headC 136 71 1 true p170 PR170 1150 1147 0 U170 169 391 132911 1637) (and (headC 136 71 1 true p171 PR171 1150 1072 0 U171 211 1874 134441 2332) (and (headC 136 71 1 true p172 PR172 1150 1011 0 U172 169 390 132517 1895) (and (headC 136 71 1 true p174 PR174 1066 995 0 U174 119 1158 122322 3396) (and (headC 136 71 1 true p176 PR176 1150 1074 0 U176 177 3728 128707 2318) (and (headC 136 71 1 true p177 PR177 1150 1024 0 U177 111 1448 136296 2729) (headC 136 71 1 true p180 PR180 1150 1038 0 U180 111 1450 136202 2837))))))))))) = true := by decide +kernel
theorem g310_0 : gapC PR310 1150 1126 U310 0 387 = true := (and_t.mp ee31).1
theorem h164 : headC 136 71 1 true p164 PR164 1150 1097 0 U164 182 3074 136609 2489 = true := (and_t.mp (and_t.mp ee31).2).1
theorem h166 : headC 136 71 1 true p166 PR166 1150 1147 0 U166 111 1638 136761 2387 = true := (and_t.mp (and_t.mp (and_t.mp ee31).2).2).1
theorem h167 : headC 136 71 1 true p167 PR167 1150 1037 0 U167 119 1116 134093 1495 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee31).2).2).2).1
theorem h168 : headC 136 71 1 true p168 PR168 1150 1007 0 U168 169 390 132509 1899 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee31).2).2).2).2).1
theorem h170 : headC 136 71 1 true p170 PR170 1150 1147 0 U170 169 391 132911 1637 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee31).2).2).2).2).2).1
theorem h171 : headC 136 71 1 true p171 PR171 1150 1072 0 U171 211 1874 134441 2332 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee31).2).2).2).2).2).2).1
theorem h172 : headC 136 71 1 true p172 PR172 1150 1011 0 U172 169 390 132517 1895 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee31).2).2).2).2).2).2).2).1
theorem h174 : headC 136 71 1 true p174 PR174 1066 995 0 U174 119 1158 122322 3396 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee31).2).2).2).2).2).2).2).2).1
theorem h176 : headC 136 71 1 true p176 PR176 1150 1074 0 U176 177 3728 128707 2318 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee31).2).2).2).2).2).2).2).2).2).1
theorem h177 : headC 136 71 1 true p177 PR177 1150 1024 0 U177 111 1448 136296 2729 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee31).2).2).2).2).2).2).2).2).2).2).1
theorem h180 : headC 136 71 1 true p180 PR180 1150 1038 0 U180 111 1450 136202 2837 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee31).2).2).2).2).2).2).2).2).2).2).2
theorem ee879 : and (smallC 136 71 360 1 true p266 [([], 4294967295)] PR266 1150 942 0 U266 169 396 132565 1778) (rightsC 71 360 PR321 1090 1016 U321 111 2827 996 [([], 4294967295)]) = true := by decide +kernel
theorem s266 : smallC 136 71 360 1 true p266 [([], 4294967295)] PR266 1150 942 0 U266 169 396 132565 1778 = true := (and_t.mp ee879).1
theorem r321_0 : rightsC 71 360 PR321 1090 1016 U321 111 2827 996 [([], 4294967295)] = true := (and_t.mp ee879).2
theorem ee1074 : and (smallC 136 71 360 1 true p591 [([], 4294967295)] PR591 1150 986 0 U591 140 420 131650 5037) (gapC PR45 1150 1028 U45 486 354) = true := by decide +kernel
theorem s591 : smallC 136 71 360 1 true p591 [([], 4294967295)] PR591 1150 986 0 U591 140 420 131650 5037 = true := (and_t.mp ee1074).1
theorem g45_486 : gapC PR45 1150 1028 U45 486 354 = true := (and_t.mp ee1074).2
theorem g132_0 : gapC PR132 1150 1104 U132 0 302 = true := by decide +kernel
theorem g612_283 : gapC PR612 1150 1224 U612 283 11 = true := by decide +kernel
end N7
