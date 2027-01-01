import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1175 : and (deadC 71 360 p980 U980 44 3473) (and (deadC 71 360 p1016 U1016 44 3473) (and (deadC 71 360 p743 U743 206 3453) (and (deadC 71 360 p1067 U1067 112 1505) (and (deadC 71 360 p1090 U1090 112 1505) (and (deadC 71 360 p732 U732 109 707) (and (deadC 71 360 p910 U910 164 1137) (and (deadC 71 360 p954 U954 164 1137) (and (deadC 71 360 p962 U962 1 3839) (and (deadC 71 360 p998 U998 1 3839) (and (deadC 71 360 p616 U616 48 4781) (deadC 71 360 p671 U671 103 26))))))))))) = true := by decide +kernel
theorem s980 : deadC 71 360 p980 U980 44 3473 = true := (and_t.mp ee1175).1
theorem s1016 : deadC 71 360 p1016 U1016 44 3473 = true := (and_t.mp (and_t.mp ee1175).2).1
theorem s743 : deadC 71 360 p743 U743 206 3453 = true := (and_t.mp (and_t.mp (and_t.mp ee1175).2).2).1
theorem s1067 : deadC 71 360 p1067 U1067 112 1505 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1175).2).2).2).1
theorem s1090 : deadC 71 360 p1090 U1090 112 1505 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1175).2).2).2).2).1
theorem s732 : deadC 71 360 p732 U732 109 707 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1175).2).2).2).2).2).1
theorem s910 : deadC 71 360 p910 U910 164 1137 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1175).2).2).2).2).2).2).1
theorem s954 : deadC 71 360 p954 U954 164 1137 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1175).2).2).2).2).2).2).2).1
theorem s962 : deadC 71 360 p962 U962 1 3839 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1175).2).2).2).2).2).2).2).2).1
theorem s998 : deadC 71 360 p998 U998 1 3839 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1175).2).2).2).2).2).2).2).2).2).1
theorem s616 : deadC 71 360 p616 U616 48 4781 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1175).2).2).2).2).2).2).2).2).2).2).1
theorem s671 : deadC 71 360 p671 U671 103 26 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1175).2).2).2).2).2).2).2).2).2).2).2
theorem ee864 : and (gapC PR9 1150 998 U9 0 840) (gapC PR444 1150 1087 U444 565 275) = true := by decide +kernel
theorem g9_0 : gapC PR9 1150 998 U9 0 840 = true := (and_t.mp ee864).1
theorem g444_565 : gapC PR444 1150 1087 U444 565 275 = true := (and_t.mp ee864).2
theorem ee809 : and (gapC PR507 1150 1058 U507 488 352) (rightsC 71 360 PR198 1150 1078 U198 211 2121 4850 [([], 4294967295)]) = true := by decide +kernel
theorem g507_488 : gapC PR507 1150 1058 U507 488 352 = true := (and_t.mp ee809).1
theorem r198_0 : rightsC 71 360 PR198 1150 1078 U198 211 2121 4850 [([], 4294967295)] = true := (and_t.mp ee809).2
theorem g596_0 : gapC PR596 1150 1053 U596 0 752 = true := by decide +kernel
theorem g399_296 : gapC PR399 1150 1148 U399 296 234 = true := by decide +kernel
end N7
