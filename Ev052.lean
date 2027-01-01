import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1157 : and (deadC 71 360 p904 U904 149 836) (and (deadC 71 360 p948 U948 149 836) (and (deadC 71 360 p901 U901 115 4263) (and (deadC 71 360 p945 U945 115 4263) (and (deadC 71 360 p981 U981 115 4263) (and (deadC 71 360 p1017 U1017 115 4263) (and (deadC 71 360 p984 U984 149 836) (and (deadC 71 360 p1020 U1020 149 836) (and (deadC 71 360 p648 U648 111 2126) (and (deadC 71 360 p966 U966 49 2579) (and (deadC 71 360 p1002 U1002 49 2579) (deadC 71 360 p867 U867 38 2974))))))))))) = true := by decide +kernel
theorem s904 : deadC 71 360 p904 U904 149 836 = true := (and_t.mp ee1157).1
theorem s948 : deadC 71 360 p948 U948 149 836 = true := (and_t.mp (and_t.mp ee1157).2).1
theorem s901 : deadC 71 360 p901 U901 115 4263 = true := (and_t.mp (and_t.mp (and_t.mp ee1157).2).2).1
theorem s945 : deadC 71 360 p945 U945 115 4263 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1157).2).2).2).1
theorem s981 : deadC 71 360 p981 U981 115 4263 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1157).2).2).2).2).1
theorem s1017 : deadC 71 360 p1017 U1017 115 4263 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1157).2).2).2).2).2).1
theorem s984 : deadC 71 360 p984 U984 149 836 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1157).2).2).2).2).2).2).1
theorem s1020 : deadC 71 360 p1020 U1020 149 836 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1157).2).2).2).2).2).2).2).1
theorem s648 : deadC 71 360 p648 U648 111 2126 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1157).2).2).2).2).2).2).2).2).1
theorem s966 : deadC 71 360 p966 U966 49 2579 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1157).2).2).2).2).2).2).2).2).2).1
theorem s1002 : deadC 71 360 p1002 U1002 49 2579 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1157).2).2).2).2).2).2).2).2).2).2).1
theorem s867 : deadC 71 360 p867 U867 38 2974 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1157).2).2).2).2).2).2).2).2).2).2).2
theorem ee550 : and (gapC PR611 1150 1149 U611 0 54) (leftC 71 PR199 1150 1118 U199 1118 [] 2147483647) = true := by decide +kernel
theorem g611_0 : gapC PR611 1150 1149 U611 0 54 = true := (and_t.mp ee550).1
theorem l199_0 : leftC 71 PR199 1150 1118 U199 1118 [] 2147483647 = true := (and_t.mp ee550).2
theorem ee965 : and (smallC 136 71 360 1 true p565 [([], 4294967295)] PR565 904 763 0 U565 111 4720 104857 4387) (smallC 136 71 360 1 true p585 [([], 4294967295)] PR585 1150 972 0 U585 169 965 130709 3664) = true := by decide +kernel
theorem s565 : smallC 136 71 360 1 true p565 [([], 4294967295)] PR565 904 763 0 U565 111 4720 104857 4387 = true := (and_t.mp ee965).1
theorem s585 : smallC 136 71 360 1 true p585 [([], 4294967295)] PR585 1150 972 0 U585 169 965 130709 3664 = true := (and_t.mp ee965).2
theorem g194_0 : gapC PR194 1150 1054 U194 0 548 = true := by decide +kernel
theorem g611_626 : gapC PR611 1150 1149 U611 626 159 = true := by decide +kernel
end N7
