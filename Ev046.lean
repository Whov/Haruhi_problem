import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1151 : and (deadC 71 360 p769 U769 48 2608) (and (deadC 71 360 p885 U885 141 3227) (and (deadC 71 360 p929 U929 141 3227) (and (deadC 71 360 p730 U730 206 546) (and (deadC 71 360 p1031 U1031 19 4527) (and (deadC 71 360 p965 U965 141 3227) (and (deadC 71 360 p1001 U1001 141 3227) (and (deadC 71 360 p729 U729 135 1522) (and (deadC 71 360 p828 U828 93 3950) (and (deadC 71 360 p835 U835 93 3950) (and (deadC 71 360 p905 U905 220 710) (deadC 71 360 p949 U949 220 710))))))))))) = true := by decide +kernel
theorem s769 : deadC 71 360 p769 U769 48 2608 = true := (and_t.mp ee1151).1
theorem s885 : deadC 71 360 p885 U885 141 3227 = true := (and_t.mp (and_t.mp ee1151).2).1
theorem s929 : deadC 71 360 p929 U929 141 3227 = true := (and_t.mp (and_t.mp (and_t.mp ee1151).2).2).1
theorem s730 : deadC 71 360 p730 U730 206 546 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1151).2).2).2).1
theorem s1031 : deadC 71 360 p1031 U1031 19 4527 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1151).2).2).2).2).1
theorem s965 : deadC 71 360 p965 U965 141 3227 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1151).2).2).2).2).2).1
theorem s1001 : deadC 71 360 p1001 U1001 141 3227 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1151).2).2).2).2).2).2).1
theorem s729 : deadC 71 360 p729 U729 135 1522 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1151).2).2).2).2).2).2).2).1
theorem s828 : deadC 71 360 p828 U828 93 3950 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1151).2).2).2).2).2).2).2).2).1
theorem s835 : deadC 71 360 p835 U835 93 3950 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1151).2).2).2).2).2).2).2).2).2).1
theorem s905 : deadC 71 360 p905 U905 220 710 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1151).2).2).2).2).2).2).2).2).2).2).1
theorem s949 : deadC 71 360 p949 U949 220 710 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1151).2).2).2).2).2).2).2).2).2).2).2
theorem ee1089 : and (gapC PR428 1150 1128 U428 420 420) (smallC 136 71 360 1 true p420 [([], 4294967295)] PR420 1150 941 0 U420 169 2724 131901 2441) = true := by decide +kernel
theorem g428_420 : gapC PR428 1150 1128 U428 420 420 = true := (and_t.mp ee1089).1
theorem s420 : smallC 136 71 360 1 true p420 [([], 4294967295)] PR420 1150 941 0 U420 169 2724 131901 2441 = true := (and_t.mp ee1089).2
theorem ee763 : and (gapC PR612 1150 1224 U612 14 6) (rightsC 71 360 PR262 1150 1007 U262 169 1749 390 [([], 4294967295)]) = true := by decide +kernel
theorem g612_14 : gapC PR612 1150 1224 U612 14 6 = true := (and_t.mp ee763).1
theorem r262_0 : rightsC 71 360 PR262 1150 1007 U262 169 1749 390 [([], 4294967295)] = true := (and_t.mp ee763).2
theorem g491_0 : gapC PR491 1150 1001 U491 0 598 = true := by decide +kernel
theorem g182_0 : gapC PR182 1150 1107 U182 0 446 = true := by decide +kernel
end N7
