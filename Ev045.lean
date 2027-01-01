import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1150 : and (deadC 71 360 p839 U839 56 584) (and (deadC 71 360 p829 U829 169 1324) (and (deadC 71 360 p836 U836 169 1324) (and (deadC 71 360 p689 U689 69 254) (and (deadC 71 360 p707 U707 69 254) (and (deadC 71 360 p790 U790 175 1895) (and (deadC 71 360 p813 U813 175 1895) (and (deadC 71 360 p736 U736 67 4979) (and (deadC 71 360 p651 U651 48 2458) (and (deadC 71 360 p677 U677 69 254) (and (deadC 71 360 p683 U683 69 254) (deadC 71 360 p638 U638 190 977))))))))))) = true := by decide +kernel
theorem s839 : deadC 71 360 p839 U839 56 584 = true := (and_t.mp ee1150).1
theorem s829 : deadC 71 360 p829 U829 169 1324 = true := (and_t.mp (and_t.mp ee1150).2).1
theorem s836 : deadC 71 360 p836 U836 169 1324 = true := (and_t.mp (and_t.mp (and_t.mp ee1150).2).2).1
theorem s689 : deadC 71 360 p689 U689 69 254 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1150).2).2).2).1
theorem s707 : deadC 71 360 p707 U707 69 254 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1150).2).2).2).2).1
theorem s790 : deadC 71 360 p790 U790 175 1895 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1150).2).2).2).2).2).1
theorem s813 : deadC 71 360 p813 U813 175 1895 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1150).2).2).2).2).2).2).1
theorem s736 : deadC 71 360 p736 U736 67 4979 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1150).2).2).2).2).2).2).2).1
theorem s651 : deadC 71 360 p651 U651 48 2458 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1150).2).2).2).2).2).2).2).2).1
theorem s677 : deadC 71 360 p677 U677 69 254 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1150).2).2).2).2).2).2).2).2).2).1
theorem s683 : deadC 71 360 p683 U683 69 254 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1150).2).2).2).2).2).2).2).2).2).2).1
theorem s638 : deadC 71 360 p638 U638 190 977 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1150).2).2).2).2).2).2).2).2).2).2).2
theorem ee1081 : and (rightsC 71 360 PR224 1150 1117 U224 69 1896 536 [([], 4294967295)]) (rightsC 71 360 PR50 1150 1149 U50 111 2203 3084 [([], 4294967295)]) = true := by decide +kernel
theorem r224_0 : rightsC 71 360 PR224 1150 1117 U224 69 1896 536 [([], 4294967295)] = true := (and_t.mp ee1081).1
theorem r50_0 : rightsC 71 360 PR50 1150 1149 U50 111 2203 3084 [([], 4294967295)] = true := (and_t.mp ee1081).2
theorem ee874 : and (smallC 136 71 360 1 true p383 [([], 4294967295)] PR383 1150 964 0 U383 140 327 134019 2646) (smallC 136 71 360 1 true p453 [([], 4294967295)] PR453 1150 886 0 U453 119 1296 130520 4917) = true := by decide +kernel
theorem s383 : smallC 136 71 360 1 true p383 [([], 4294967295)] PR383 1150 964 0 U383 140 327 134019 2646 = true := (and_t.mp ee874).1
theorem s453 : smallC 136 71 360 1 true p453 [([], 4294967295)] PR453 1150 886 0 U453 119 1296 130520 4917 = true := (and_t.mp ee874).2
theorem g597_0 : gapC PR597 1150 1041 U597 0 737 = true := by decide +kernel
theorem g53_0 : gapC PR53 1150 1143 U53 0 206 = true := by decide +kernel
end N7
