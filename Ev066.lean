import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1171 : and (deadC 71 360 p909 U909 243 4667) (and (deadC 71 360 p953 U953 243 4667) (and (deadC 71 360 p989 U989 243 4667) (and (deadC 71 360 p1025 U1025 243 4667) (and (deadC 71 360 p788 U788 17 3496) (and (deadC 71 360 p811 U811 17 3496) (and (deadC 71 360 p879 U879 22 4247) (and (deadC 71 360 p923 U923 22 4247) (and (deadC 71 360 p649 U649 111 2006) (and (deadC 71 360 p740 U740 196 4889) (and (deadC 71 360 p1050 U1050 19 1785) (deadC 71 360 p650 U650 19 230))))))))))) = true := by decide +kernel
theorem s909 : deadC 71 360 p909 U909 243 4667 = true := (and_t.mp ee1171).1
theorem s953 : deadC 71 360 p953 U953 243 4667 = true := (and_t.mp (and_t.mp ee1171).2).1
theorem s989 : deadC 71 360 p989 U989 243 4667 = true := (and_t.mp (and_t.mp (and_t.mp ee1171).2).2).1
theorem s1025 : deadC 71 360 p1025 U1025 243 4667 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1171).2).2).2).1
theorem s788 : deadC 71 360 p788 U788 17 3496 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1171).2).2).2).2).1
theorem s811 : deadC 71 360 p811 U811 17 3496 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1171).2).2).2).2).2).1
theorem s879 : deadC 71 360 p879 U879 22 4247 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1171).2).2).2).2).2).2).1
theorem s923 : deadC 71 360 p923 U923 22 4247 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1171).2).2).2).2).2).2).2).1
theorem s649 : deadC 71 360 p649 U649 111 2006 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1171).2).2).2).2).2).2).2).2).1
theorem s740 : deadC 71 360 p740 U740 196 4889 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1171).2).2).2).2).2).2).2).2).2).1
theorem s1050 : deadC 71 360 p1050 U1050 19 1785 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1171).2).2).2).2).2).2).2).2).2).2).1
theorem s650 : deadC 71 360 p650 U650 19 230 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1171).2).2).2).2).2).2).2).2).2).2).2
theorem ee1044 : and (smallC 136 71 360 1 true p74 [([], 4294967295)] PR74 1090 928 0 U74 148 2263 124280 1999) (smallC 136 71 360 1 true p295 [([], 4294967295)] PR295 1150 861 0 U295 248 876 127954 2858) = true := by decide +kernel
theorem s74 : smallC 136 71 360 1 true p74 [([], 4294967295)] PR74 1090 928 0 U74 148 2263 124280 1999 = true := (and_t.mp ee1044).1
theorem s295 : smallC 136 71 360 1 true p295 [([], 4294967295)] PR295 1150 861 0 U295 248 876 127954 2858 = true := (and_t.mp ee1044).2
theorem ee750 : and (smallC 136 71 360 1 true p64 [([], 4294967295)] PR64 1150 1113 0 U64 148 1682 131026 2338) (gapC PR548 1150 1080 U548 784 56) = true := by decide +kernel
theorem s64 : smallC 136 71 360 1 true p64 [([], 4294967295)] PR64 1150 1113 0 U64 148 1682 131026 2338 = true := (and_t.mp ee750).1
theorem g548_784 : gapC PR548 1150 1080 U548 784 56 = true := (and_t.mp ee750).2
theorem g327_0 : gapC PR327 1150 1060 U327 0 244 = true := by decide +kernel
theorem g579_0 : gapC PR579 1150 1070 U579 0 254 = true := by decide +kernel
end N7
