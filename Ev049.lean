import Nums0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem ee1154 : and (deadC 71 360 p760 U760 6 2364) (and (deadC 71 360 p629 U629 101 578) (and (deadC 71 360 p674 U674 90 4667) (and (deadC 71 360 p652 U652 22 1436) (and (deadC 71 360 p862 U862 59 3382) (and (deadC 71 360 p621 U621 4 1396) (and (deadC 71 360 p754 U754 30 2094) (and (deadC 71 360 p691 U691 62 1154) (and (deadC 71 360 p709 U709 62 1154) (and (deadC 71 360 p742 U742 280 1151) (and (deadC 71 360 p902 U902 186 4617) (deadC 71 360 p946 U946 186 4617))))))))))) = true := by decide +kernel
theorem s760 : deadC 71 360 p760 U760 6 2364 = true := (and_t.mp ee1154).1
theorem s629 : deadC 71 360 p629 U629 101 578 = true := (and_t.mp (and_t.mp ee1154).2).1
theorem s674 : deadC 71 360 p674 U674 90 4667 = true := (and_t.mp (and_t.mp (and_t.mp ee1154).2).2).1
theorem s652 : deadC 71 360 p652 U652 22 1436 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1154).2).2).2).1
theorem s862 : deadC 71 360 p862 U862 59 3382 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1154).2).2).2).2).1
theorem s621 : deadC 71 360 p621 U621 4 1396 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1154).2).2).2).2).2).1
theorem s754 : deadC 71 360 p754 U754 30 2094 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1154).2).2).2).2).2).2).1
theorem s691 : deadC 71 360 p691 U691 62 1154 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1154).2).2).2).2).2).2).2).1
theorem s709 : deadC 71 360 p709 U709 62 1154 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1154).2).2).2).2).2).2).2).2).1
theorem s742 : deadC 71 360 p742 U742 280 1151 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1154).2).2).2).2).2).2).2).2).2).1
theorem s902 : deadC 71 360 p902 U902 186 4617 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1154).2).2).2).2).2).2).2).2).2).2).1
theorem s946 : deadC 71 360 p946 U946 186 4617 = true := (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp (and_t.mp ee1154).2).2).2).2).2).2).2).2).2).2).2
theorem ee737 : and (gapC PR201 1150 1040 U201 420 420) (smallC 136 71 360 1 true p298 [([], 4294967295)] PR298 1150 892 0 U298 93 200 122120 4123) = true := by decide +kernel
theorem g201_420 : gapC PR201 1150 1040 U201 420 420 = true := (and_t.mp ee737).1
theorem s298 : smallC 136 71 360 1 true p298 [([], 4294967295)] PR298 1150 892 0 U298 93 200 122120 4123 = true := (and_t.mp ee737).2
theorem ee602 : and (gapC PR610 1150 1149 U610 570 91) (leftC 71 PR164 1150 1097 U164 1097 [] 2147483647) = true := by decide +kernel
theorem g610_570 : gapC PR610 1150 1149 U610 570 91 = true := (and_t.mp ee602).1
theorem l164_0 : leftC 71 PR164 1150 1097 U164 1097 [] 2147483647 = true := (and_t.mp ee602).2
theorem g338_0 : gapC PR338 1150 987 U338 0 830 = true := by decide +kernel
theorem g336_209 : gapC PR336 1150 1146 U336 209 199 = true := by decide +kernel
end N7
