import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1166 : and (deadC 71 360 p764 U764 19 1077) (and (deadC 71 360 p701 U701 107 1616) (and (deadC 71 360 p719 U719 107 1616) (and (deadC 71 360 p697 U697 178 4506) (and (deadC 71 360 p715 U715 178 4506) (and (deadC 71 360 p761 U761 19 1077) (and (deadC 71 360 p762 U762 19 1077) (and (deadC 71 360 p789 U789 25 4785) (and (deadC 71 360 p812 U812 25 4785) (and (deadC 71 360 p699 U699 249 4778) (and (deadC 71 360 p717 U717 249 4778) (deadC 71 360 p735 U735 38 2805))))))))))) = true := by decide +kernel
theorem s764 : deadC 71 360 p764 U764 19 1077 = true := (and_t.mp ee1166).1
theorem s701 : deadC 71 360 p701 U701 107 1616 = true := (and_t.mp (and_t.mp ee1166).2).1
theorem s719 : deadC 71 360 p719 U719 107 1616 = true := (and_t.mp (and_t.mp (and_t.mp ee1166).2).2).1
theorem s697 : deadC 71 360 p697 U697 178 4506 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1166).2).2).2).1
theorem s715 : deadC 71 360 p715 U715 178 4506 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1166).2).2).2).2).1
theorem s761 : deadC 71 360 p761 U761 19 1077 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1166).2).2).2).2).2).1
theorem s762 : deadC 71 360 p762 U762 19 1077 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1166).2).2).2).2).2).2).1
theorem s789 : deadC 71 360 p789 U789 25 4785 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1166).2).2).2).2).2).2).2).1
theorem s812 : deadC 71 360 p812 U812 25 4785 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1166).2).2).2).2).2).2).2).2).1
theorem s699 : deadC 71 360 p699 U699 249 4778 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1166).2).2).2).2).2).2).2).2).2).1
theorem s717 : deadC 71 360 p717 U717 249 4778 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1166).2).2).2).2).2).2).2).2).2).2).1
theorem s735 : deadC 71 360 p735 U735 38 2805 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1166).2).2).2).2).2).2).2).2).2).2).2
theorem ee1059 : and (rightsC 71 360 PR435 1150 1083 U435 111 2698 726 [([], 4294967295)]) (rightsC 71 360 PR447 1150 1054 U447 169 1873 367 [([], 4294967295)]) = true := by decide +kernel
theorem r435_0 : rightsC 71 360 PR435 1150 1083 U435 111 2698 726 [([], 4294967295)] = true := (and_t.mp ee1059).1
theorem r447_0 : rightsC 71 360 PR447 1150 1054 U447 169 1873 367 [([], 4294967295)] = true := (and_t.mp ee1059).2
theorem ee990 : and (gapC PR163 1150 1057 U163 430 410) (gapC PR318 1150 1129 U318 613 227) = true := by decide +kernel
theorem g163_430 : gapC PR163 1150 1057 U163 430 410 = true := (and_t.mp ee990).1
theorem g318_613 : gapC PR318 1150 1129 U318 613 227 = true := (and_t.mp ee990).2
theorem g240_0 : gapC PR240 1150 1056 U240 0 684 = true := by decide +kernel
theorem g303_36 : gapC PR303 1150 1149 U303 36 48 = true := by decide +kernel
end N7
