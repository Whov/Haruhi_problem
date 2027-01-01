import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1145 : and (gapC PR261 1150 1026 U261 624 216) (and (gapC PR303 1150 1149 U303 824 16) (and (smallC 136 71 360 1 true p575 [([], 4294967295)] PR575 1090 750 0 U575 177 2289 116769 7152) (and (leftC 71 PR365 1150 1096 U365 1096 [] 2147483647) (and (gapC PR260 1150 1044 U260 629 211) (and (gapC PR118 1150 1106 U118 707 133) (smallC 136 71 360 1 true p297 [([], 4294967295)] PR297 1150 735 0 U297 193 966 120915 2871)))))) = true := by decide +kernel
theorem g261_624 : gapC PR261 1150 1026 U261 624 216 = true := (and_t.mp ee1145).1
theorem g303_824 : gapC PR303 1150 1149 U303 824 16 = true := (and_t.mp (and_t.mp ee1145).2).1
theorem s575 : smallC 136 71 360 1 true p575 [([], 4294967295)] PR575 1090 750 0 U575 177 2289 116769 7152 = true := (and_t.mp (and_t.mp (and_t.mp ee1145).2).2).1
theorem l365_0 : leftC 71 PR365 1150 1096 U365 1096 [] 2147483647 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1145).2).2).2).1
theorem g260_629 : gapC PR260 1150 1044 U260 629 211 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1145).2).2).2).2).1
theorem g118_707 : gapC PR118 1150 1106 U118 707 133 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1145).2).2).2).2).2).1
theorem s297 : smallC 136 71 360 1 true p297 [([], 4294967295)] PR297 1150 735 0 U297 193 966 120915 2871 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1145).2).2).2).2).2).2
theorem ee745 : and (gapC PR570 1150 1149 U570 0 50) (smallC 136 71 360 1 true p304 [([], 4294967295)] PR304 1150 706 0 U304 172 128 118259 4348) = true := by decide +kernel
theorem g570_0 : gapC PR570 1150 1149 U570 0 50 = true := (and_t.mp ee745).1
theorem s304 : smallC 136 71 360 1 true p304 [([], 4294967295)] PR304 1150 706 0 U304 172 128 118259 4348 = true := (and_t.mp ee745).2
theorem ee919 : and (rightsC 71 360 PR9 1150 998 U9 161 3105 421 [([27], 4294967295)]) (rightsC 71 360 PR96 1150 1075 U96 211 2500 3968 [([], 4294967295)]) = true := by decide +kernel
theorem r9_0 : rightsC 71 360 PR9 1150 998 U9 161 3105 421 [([27], 4294967295)] = true := (and_t.mp ee919).1
theorem r96_0 : rightsC 71 360 PR96 1150 1075 U96 211 2500 3968 [([], 4294967295)] = true := (and_t.mp ee919).2
theorem g332_0 : gapC PR332 1150 1099 U332 0 168 = true := by decide +kernel
theorem g293_84 : gapC PR293 1090 1085 U293 84 120 = true := by decide +kernel
end N7
