import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1183 : and (deadC 71 360 p819 U819 69 512) (and (deadC 71 360 p820 U820 69 512) (and (deadC 71 360 p893 U893 76 224) (and (deadC 71 360 p896 U896 76 200) (and (deadC 71 360 p937 U937 76 224) (and (deadC 71 360 p940 U940 76 200) (and (deadC 71 360 p973 U973 76 224) (and (deadC 71 360 p976 U976 76 200) (and (deadC 71 360 p1009 U1009 76 224) (and (deadC 71 360 p1012 U1012 76 200) (and (deadC 71 360 p1063 U1063 175 850) (deadC 71 360 p1086 U1086 175 850))))))))))) = true := by decide +kernel
theorem s819 : deadC 71 360 p819 U819 69 512 = true := (and_t.mp ee1183).1
theorem s820 : deadC 71 360 p820 U820 69 512 = true := (and_t.mp (and_t.mp ee1183).2).1
theorem s893 : deadC 71 360 p893 U893 76 224 = true := (and_t.mp (and_t.mp (and_t.mp ee1183).2).2).1
theorem s896 : deadC 71 360 p896 U896 76 200 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1183).2).2).2).1
theorem s937 : deadC 71 360 p937 U937 76 224 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1183).2).2).2).2).1
theorem s940 : deadC 71 360 p940 U940 76 200 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1183).2).2).2).2).2).1
theorem s973 : deadC 71 360 p973 U973 76 224 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1183).2).2).2).2).2).2).1
theorem s976 : deadC 71 360 p976 U976 76 200 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1183).2).2).2).2).2).2).2).1
theorem s1009 : deadC 71 360 p1009 U1009 76 224 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1183).2).2).2).2).2).2).2).2).1
theorem s1012 : deadC 71 360 p1012 U1012 76 200 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1183).2).2).2).2).2).2).2).2).2).1
theorem s1063 : deadC 71 360 p1063 U1063 175 850 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1183).2).2).2).2).2).2).2).2).2).2).1
theorem s1086 : deadC 71 360 p1086 U1086 175 850 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1183).2).2).2).2).2).2).2).2).2).2).2
theorem ee1013 : and (gapC PR225 1150 1142 U225 630 210) (smallC 136 71 360 1 true p141 [([], 4294967295)] PR141 982 910 0 U141 64 1926 107788 2125) = true := by decide +kernel
theorem g225_630 : gapC PR225 1150 1142 U225 630 210 = true := (and_t.mp ee1013).1
theorem s141 : smallC 136 71 360 1 true p141 [([], 4294967295)] PR141 982 910 0 U141 64 1926 107788 2125 = true := (and_t.mp ee1013).2
theorem ee582 : and (gapC PR38 1150 1112 U38 319 193) (leftC 71 PR242 1150 1134 U242 1134 [] 2147483647) = true := by decide +kernel
theorem g38_319 : gapC PR38 1150 1112 U38 319 193 = true := (and_t.mp ee582).1
theorem l242_0 : leftC 71 PR242 1150 1134 U242 1134 [] 2147483647 = true := (and_t.mp ee582).2
theorem g485_313 : gapC PR485 1066 971 U485 313 444 = true := by decide +kernel
theorem g303_410 : gapC PR303 1150 1149 U303 410 58 = true := by decide +kernel
end N7
