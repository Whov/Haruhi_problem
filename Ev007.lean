import Nums
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem s128 : smallC 135 75 400 1 false p128 PR128 460 376 0 U128 75 134 49877 5240 = true := by decide +kernel
theorem g252_0 : gapC PR252 460 361 U252 0 488 = true := by decide +kernel
theorem g76_164 : gapC PR76 460 425 U76 164 132 = true := by decide +kernel
theorem g237_74 : gapC PR237 460 412 U237 74 70 = true := by decide +kernel
theorem r288_8 : rightC 75 400 PR288 460 400 U288 75 652 3902 [29, 29, 27, 29, 29, 29, 27] 2147483647 = true := by decide +kernel
theorem r314_0 : rightC 75 400 PR314 460 394 U314 150 1539 3300 [] 2013265919 = true := by decide +kernel
theorem g211_410 : gapC PR211 460 395 U211 410 430 = true := by decide +kernel
theorem r30_2 : rightC 75 400 PR30 460 452 U30 50 1612 3770 [29, 29] 2013265919 = true := by decide +kernel
theorem r288_0 : rightC 75 400 PR288 460 400 U288 75 652 3902 [] 1602224127 = true := by decide +kernel
theorem l288_0 : leftC 75 PR288 460 400 U288 400 [] 2013265919 = true := by decide +kernel
theorem l143_10 : leftC 75 PR143 460 450 U143 448 [27, 27, 29, 29, 29, 27, 29] 1610612735 = true := by decide +kernel
theorem r218_0 : rightC 75 400 PR218 460 388 U218 75 1442 1638 [] 1610612735 = true := by decide +kernel
theorem r314_1 : rightC 75 400 PR314 460 394 U314 150 1539 3300 [27] 1610612735 = true := by decide +kernel
theorem l209_0 : leftC 75 PR209 460 369 U209 369 [] 2147483647 = true := by decide +kernel
theorem h94 : headC 135 75 1 false p94 PR94 460 485 0 U94 125 3972 53794 972 = true := by decide +kernel
theorem h316 : headC 135 75 2 true p316 PR316 460 378 0 U316 125 996 53663 914 = true := by decide +kernel
end N7
