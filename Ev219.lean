import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee475 : and (gapC PR435 1150 1083 U435 0 410) (smallC 136 71 360 1 true p32 [([], 4294967295)] PR32 1150 867 0 U32 368 3632 78229 839) = true := by decide +kernel
theorem g435_0 : gapC PR435 1150 1083 U435 0 410 = true := (and_t.mp ee475).1
theorem s32 : smallC 136 71 360 1 true p32 [([], 4294967295)] PR32 1150 867 0 U32 368 3632 78229 839 = true := (and_t.mp ee475).2
theorem ee304 : and (gapC PR328 1150 1103 U328 0 156) (leftC 71 PR595 1150 981 U595 981 [] 2147483647) = true := by decide +kernel
theorem g328_0 : gapC PR328 1150 1103 U328 0 156 = true := (and_t.mp ee304).1
theorem l595_0 : leftC 71 PR595 1150 981 U595 981 [] 2147483647 = true := (and_t.mp ee304).2
theorem ee833 : and (rightsC 71 360 PR327 1150 1060 U327 161 2221 894 [([], 4294967295)]) (gapC PR366 1150 1017 U366 559 281) = true := by decide +kernel
theorem r327_0 : rightsC 71 360 PR327 1150 1060 U327 161 2221 894 [([], 4294967295)] = true := (and_t.mp ee833).1
theorem g366_559 : gapC PR366 1150 1017 U366 559 281 = true := (and_t.mp ee833).2
theorem ee584 : and (gapC PR215 1066 1065 U215 494 16) (leftC 71 PR50 1150 1149 U50 1149 [] 2147483647) = true := by decide +kernel
theorem g215_494 : gapC PR215 1066 1065 U215 494 16 = true := (and_t.mp ee584).1
theorem l50_0 : leftC 71 PR50 1150 1149 U50 1149 [] 2147483647 = true := (and_t.mp ee584).2
theorem g570_440 : gapC PR570 1150 1149 U570 440 55 = true := by decide +kernel
end N7
