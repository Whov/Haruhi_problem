import Tgt
import Ev000
import Ev001
import Ev002
import Ev003
import Ev004
import Ev005
import Ev006
import Ev007
import Ev008
import Ev009
import Ev010
import Ev011
import Ev012
import Ev013
import Ev014
import Ev015
import Ev016
import Ev017
import Ev018
import Ev019
import Ev020
import Ev021
import Ev022
import Ev023
import Ev024
import Ev025
import Ev026
import Ev027
import Ev028
import Ev029
import Ev030
import Ev031
import Ev032
import Ev033
import Ev034
import Ev035
import Ev036
import Ev037
import Ev038
import Ev039
import Ev040
import Ev041
import Ev042
import Ev043
import Ev044
import Ev045
import Ev046
import Ev047
import Ev048
import Ev049
import Ev050
import Ev051
import Ev052
import Ev053
import Ev054
import Ev055
import Ev056
import Ev057
import Ev058
import Ev059
import Ev060
import Ev061
import Ev062
import Ev063
import Ev064
import Ev065
import Ev066
import Ev067
import Ev068
import Ev069
import Ev070
import Ev071
import Ev072
import Ev073
import Ev074
import Ev075
import Ev076
import Ev077
import Ev078
import Ev079
import Ev080
import Ev081
import Ev082
import Ev083
import Ev084
import Ev085
import Ev086
import Ev087
import Ev088
import Ev089
import Ev090
import Ev091
import Ev092
import Ev093
import Ev094
import Ev095
import Ev096
import Ev097
import Ev098
import Ev099
import Ev100
import Ev101
import Ev102
import Ev103
import Ev104
import Ev105
import Ev106
import Ev107
import Ev108
import Ev109
import Ev110
import Ev111
import Ev112
import Ev113
import Ev114
import Ev115
import Ev116
import Ev117
import Ev118
import Ev119
import Ev120
import Ev121
import Ev122
import Ev123
import Ev124
import Ev125
import Ev126
import Ev127
import Ev128
import Ev129
import Ev130
import Ev131
import Ev132
import Ev133
import Ev134
import Ev135
import Ev136
import Ev137
import Ev138
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem d4 : Dead 135 75 (fun k => k = 1) p4 := deadC_ok (by decide) (by decide) s4 _ hT1
theorem d10 : Dead 135 75 (fun k => k = 1) p10 := dead_of (by decide) (small_ok (by decide) (by decide) s10) _ (fun k h => h) hT1
theorem d16 : Dead 135 75 (fun k => k = 1) p16 := deadC_ok (by decide) (by decide) s16 _ hT1
theorem Hd22 : Head 135 75 1 false p22 PR22 460 400 0 U22 75 1615 53017 2124 := head_ok h22
theorem G22 : ∀ r < 840, RingOK PR22 460 400 U22 r := rings_all (gapC_ok Hd22.hk Hd22.hG Hd22.hU (by decide) g22_0)
theorem L22 : Good NB (ruleL PR22 460 400 75) ⟨U22,0,400-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd22.hk Hd22.hG (by decide) (by decide) Hd22.hU (by decide) (by decide +kernel) (fa_cons l22_0 fa_nil)
theorem R22 : Good NF (ruleR PR22 460 400 75 400) ⟨U22,75,2124,1615⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd22.hk Hd22.hG (by decide) (by decide) Hd22.hU Hd22.hu (by decide) Hd22.hy (by decide +kernel) (fa_cons r22_0 fa_nil)
theorem d22 : Dead 135 75 (fun k => k = 1) p22 := dead_of (by decide) (closed_of Hd22 G22 L22 (Or.inr R22)) _ (fun k h => h) hT1
theorem d28 : Dead 135 75 (fun k => k = 1) p28 := dead_of (by decide) (small_ok (by decide) (by decide) s28) _ (fun k h => h) hT1
theorem Hd34 : Head 135 75 1 false p34 PR34 460 462 0 U34 75 3084 51518 3685 := head_ok h34
theorem G34 : ∀ r < 840, RingOK PR34 460 462 U34 r := rings_all (gapC_ok Hd34.hk Hd34.hG Hd34.hU (by decide) g34_0)
theorem L34 : Good NB (ruleL PR34 460 462 75) ⟨U34,0,462-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd34.hk Hd34.hG (by decide) (by decide) Hd34.hU (by decide) (by decide +kernel) (fa_cons l34_0 fa_nil)
theorem R34 : Good NF (ruleR PR34 460 462 75 400) ⟨U34,75,3685,3084⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd34.hk Hd34.hG (by decide) (by decide) Hd34.hU Hd34.hu (by decide) Hd34.hy (by decide +kernel) (fa_cons r34_0 fa_nil)
theorem d34 : Dead 135 75 (fun k => k = 1) p34 := dead_of (by decide) (closed_of Hd34 G34 L34 (Or.inr R34)) _ (fun k h => h) hT1
theorem d40 : Dead 135 75 (fun k => k = 1) p40 := dead_of (by decide) (small_ok (by decide) (by decide) s40) _ (fun k h => h) hT1
theorem Hd46 : Head 135 75 1 false p46 PR46 460 458 0 U46 75 4154 50730 3089 := head_ok h46
theorem G46 : ∀ r < 840, RingOK PR46 460 458 U46 r := rings_all (rings_cat (gapC_ok Hd46.hk Hd46.hG Hd46.hU (by decide) g46_0) (gapC_ok Hd46.hk Hd46.hG Hd46.hU (by decide) g46_771))
theorem L46 : Good NB (ruleL PR46 460 458 75) ⟨U46,0,458-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd46.hk Hd46.hG (by decide) (by decide) Hd46.hU (by decide) (by decide +kernel) (fa_cons l46_0 fa_nil)
theorem R46 : Good NF (ruleR PR46 460 458 75 400) ⟨U46,75,3089,4154⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd46.hk Hd46.hG (by decide) (by decide) Hd46.hU Hd46.hu (by decide) Hd46.hy (by decide +kernel) (fa_cons r46_0 fa_nil)
theorem d46 : Dead 135 75 (fun k => k = 1) p46 := dead_of (by decide) (closed_of Hd46 G46 L46 (Or.inr R46)) _ (fun k h => h) hT1
theorem Hd52 : Head 135 75 1 false p52 PR52 460 482 0 U52 250 2186 53504 799 := head_ok h52
theorem G52 : ∀ r < 840, RingOK PR52 460 482 U52 r := rings_all (rings_cat (gapC_ok Hd52.hk Hd52.hG Hd52.hU (by decide) g52_0) (rings_cat (gapC_ok Hd52.hk Hd52.hG Hd52.hU (by decide) g52_56) (rings_cat (gapC_ok Hd52.hk Hd52.hG Hd52.hU (by decide) g52_128) (rings_cat (gapC_ok Hd52.hk Hd52.hG Hd52.hU (by decide) g52_152) (rings_cat (gapC_ok Hd52.hk Hd52.hG Hd52.hU (by decide) g52_158) (rings_cat (gapC_ok Hd52.hk Hd52.hG Hd52.hU (by decide) g52_182) (rings_cat (gapC_ok Hd52.hk Hd52.hG Hd52.hU (by decide) g52_240) (rings_cat (gapC_ok Hd52.hk Hd52.hG Hd52.hU (by decide) g52_288) (rings_cat (gapC_ok Hd52.hk Hd52.hG Hd52.hU (by decide) g52_314) (rings_cat (gapC_ok Hd52.hk Hd52.hG Hd52.hU (by decide) g52_362) (rings_cat (gapC_ok Hd52.hk Hd52.hG Hd52.hU (by decide) g52_374) (rings_cat (gapC_ok Hd52.hk Hd52.hG Hd52.hU (by decide) g52_414) (rings_cat (gapC_ok Hd52.hk Hd52.hG Hd52.hU (by decide) g52_470) (rings_cat (gapC_ok Hd52.hk Hd52.hG Hd52.hU (by decide) g52_512) (rings_cat (gapC_ok Hd52.hk Hd52.hG Hd52.hU (by decide) g52_552) (gapC_ok Hd52.hk Hd52.hG Hd52.hU (by decide) g52_612))))))))))))))))
theorem L52 : Good NB (ruleL PR52 460 482 75) ⟨U52,0,482-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd52.hk Hd52.hG (by decide) (by decide) Hd52.hU (by decide) (by decide +kernel) (fa_cons l52_0 fa_nil)
theorem R52 : Good NF (ruleR PR52 460 482 75 400) ⟨U52,250,799,2186⟩ := right_ok (B := 7) (ps := [([], 1543503871), ([26], 1610612735), ([26, 29], 1610612735), ([26, 29, 29], 2013265919), ([26, 29, 29, 27], 1610612735), ([26, 29, 29, 27, 29], 1610612735), ([26, 29, 29, 27, 29, 29], 1610612735), ([26, 29, 29, 27, 29, 29, 29], 2147483647), ([29], 1946157055), ([29, 26], 2147483647), ([29, 27], 1610612735), ([29, 27, 29], 1610612735), ([29, 27, 29, 29], 1610612735), ([29, 27, 29, 29, 29], 2147483647)]) Hd52.hk Hd52.hG (by decide) (by decide) Hd52.hU Hd52.hu (by decide) Hd52.hy (by decide +kernel) (fa_cons r52_0 (fa_cons r52_1 (fa_cons r52_2 (fa_cons r52_3 (fa_cons r52_4 (fa_cons r52_5 (fa_cons r52_6 (fa_cons r52_7 (fa_cons r52_8 (fa_cons r52_9 (fa_cons r52_10 (fa_cons r52_11 (fa_cons r52_12 (fa_cons r52_13 fa_nil))))))))))))))
theorem d52 : Dead 135 75 (fun k => k = 1) p52 := dead_of (by decide) (closed_of Hd52 G52 L52 (Or.inr R52)) _ (fun k h => h) hT1
theorem d58 : Dead 135 75 (fun k => k = 1) p58 := dead_of (by decide) (small_ok (by decide) (by decide) s58) _ (fun k h => h) hT1
theorem Hd64 : Head 135 75 1 false p64 PR64 460 535 0 U64 75 2594 52530 1366 := head_ok h64
theorem G64 : ∀ r < 840, RingOK PR64 460 535 U64 r := rings_all (rings_cat (gapC_ok Hd64.hk Hd64.hG Hd64.hU (by decide) g64_0) (rings_cat (gapC_ok Hd64.hk Hd64.hG Hd64.hU (by decide) g64_180) (rings_cat (gapC_ok Hd64.hk Hd64.hG Hd64.hU (by decide) g64_374) (gapC_ok Hd64.hk Hd64.hG Hd64.hU (by decide) g64_528))))
theorem L64 : Good NB (ruleL PR64 460 535 75) ⟨U64,0,535-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd64.hk Hd64.hG (by decide) (by decide) Hd64.hU (by decide) (by decide +kernel) (fa_cons l64_0 fa_nil)
theorem R64 : Good NF (ruleR PR64 460 535 75 400) ⟨U64,75,1366,2594⟩ := right_ok (B := 10) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1476395007), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29], 1610612735), ([29, 29, 29, 27, 29, 29, 29], 2080374783), ([29, 29, 29, 27, 29, 29, 29, 26], 2147483647), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 27, 29, 29, 29, 27], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29, 29, 29], 2147483647)]) Hd64.hk Hd64.hG (by decide) (by decide) Hd64.hU Hd64.hu (by decide) Hd64.hy (by decide +kernel) (fa_cons r64_0 (fa_cons r64_1 (fa_cons r64_2 (fa_cons r64_3 (fa_cons r64_4 (fa_cons r64_5 (fa_cons r64_6 (fa_cons r64_7 (fa_cons r64_8 (fa_cons r64_9 (fa_cons r64_10 (fa_cons r64_11 (fa_cons r64_12 (fa_cons r64_13 (fa_cons r64_14 (fa_cons r64_15 (fa_cons r64_16 fa_nil)))))))))))))))))
theorem d64 : Dead 135 75 (fun k => k = 1) p64 := dead_of (by decide) (closed_of Hd64 G64 L64 (Or.inr R64)) _ (fun k h => h) hT1
theorem d70 : Dead 135 75 (fun k => k = 1) p70 := dead_of (by decide) (small_ok (by decide) (by decide) s70) _ (fun k h => h) hT1
theorem Hd76 : Head 135 75 1 false p76 PR76 460 425 0 U76 250 3396 51962 904 := head_ok h76
theorem G76 : ∀ r < 840, RingOK PR76 460 425 U76 r := rings_all (rings_cat (gapC_ok Hd76.hk Hd76.hG Hd76.hU (by decide) g76_0) (rings_cat (gapC_ok Hd76.hk Hd76.hG Hd76.hU (by decide) g76_164) (rings_cat (gapC_ok Hd76.hk Hd76.hG Hd76.hU (by decide) g76_296) (rings_cat (gapC_ok Hd76.hk Hd76.hG Hd76.hU (by decide) g76_410) (rings_cat (gapC_ok Hd76.hk Hd76.hG Hd76.hU (by decide) g76_512) (gapC_ok Hd76.hk Hd76.hG Hd76.hU (by decide) g76_740))))))
theorem L76 : Good NB (ruleL PR76 460 425 75) ⟨U76,0,425-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd76.hk Hd76.hG (by decide) (by decide) Hd76.hU (by decide) (by decide +kernel) (fa_cons l76_0 fa_nil)
theorem R76 : Good NF (ruleR PR76 460 425 75 400) ⟨U76,250,904,3396⟩ := right_ok (B := 2) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2147483647)]) Hd76.hk Hd76.hG (by decide) (by decide) Hd76.hU Hd76.hu (by decide) Hd76.hy (by decide +kernel) (fa_cons r76_0 (fa_cons r76_1 (fa_cons r76_2 fa_nil)))
theorem d76 : Dead 135 75 (fun k => k = 1) p76 := dead_of (by decide) (closed_of Hd76 G76 L76 (Or.inr R76)) _ (fun k h => h) hT1
theorem Hd82 : Head 135 75 1 false p82 PR82 460 437 0 U82 75 2222 52442 1356 := head_ok h82
theorem G82 : ∀ r < 840, RingOK PR82 460 437 U82 r := rings_all (rings_cat (gapC_ok Hd82.hk Hd82.hG Hd82.hU (by decide) g82_0) (rings_cat (gapC_ok Hd82.hk Hd82.hG Hd82.hU (by decide) g82_264) (gapC_ok Hd82.hk Hd82.hG Hd82.hU (by decide) g82_530)))
theorem L82 : Good NB (ruleL PR82 460 437 75) ⟨U82,0,437-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd82.hk Hd82.hG (by decide) (by decide) Hd82.hU (by decide) (by decide +kernel) (fa_cons l82_0 fa_nil)
theorem R82 : Good NF (ruleR PR82 460 437 75 400) ⟨U82,75,1356,2222⟩ := right_ok (B := 2) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2147483647)]) Hd82.hk Hd82.hG (by decide) (by decide) Hd82.hU Hd82.hu (by decide) Hd82.hy (by decide +kernel) (fa_cons r82_0 (fa_cons r82_1 (fa_cons r82_2 fa_nil)))
theorem d82 : Dead 135 75 (fun k => k = 1) p82 := dead_of (by decide) (closed_of Hd82 G82 L82 (Or.inr R82)) _ (fun k h => h) hT1
theorem Hd88 : Head 135 75 1 false p88 PR88 460 507 0 U88 200 1734 52882 1906 := head_ok h88
theorem G88 : ∀ r < 840, RingOK PR88 460 507 U88 r := rings_all (rings_cat (gapC_ok Hd88.hk Hd88.hG Hd88.hU (by decide) g88_0) (rings_cat (gapC_ok Hd88.hk Hd88.hG Hd88.hU (by decide) g88_182) (rings_cat (gapC_ok Hd88.hk Hd88.hG Hd88.hU (by decide) g88_368) (gapC_ok Hd88.hk Hd88.hG Hd88.hU (by decide) g88_591))))
theorem L88 : Good NB (ruleL PR88 460 507 75) ⟨U88,0,507-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd88.hk Hd88.hG (by decide) (by decide) Hd88.hU (by decide) (by decide +kernel) (fa_cons l88_0 fa_nil)
theorem R88 : Good NF (ruleR PR88 460 507 75 400) ⟨U88,200,1906,1734⟩ := right_ok (B := 8) (ps := [([], 2013265919), ([27], 1610612735), ([27, 29], 1610612735), ([27, 29, 29], 1610612735), ([27, 29, 29, 29], 1946157055), ([27, 29, 29, 29, 26], 1610612735), ([27, 29, 29, 29, 26, 29], 2147483647), ([27, 29, 29, 29, 27], 1610612735), ([27, 29, 29, 29, 27, 29], 1610612735), ([27, 29, 29, 29, 27, 29, 29], 2013265919), ([27, 29, 29, 29, 27, 29, 29, 27], 2147483647)]) Hd88.hk Hd88.hG (by decide) (by decide) Hd88.hU Hd88.hu (by decide) Hd88.hy (by decide +kernel) (fa_cons r88_0 (fa_cons r88_1 (fa_cons r88_2 (fa_cons r88_3 (fa_cons r88_4 (fa_cons r88_5 (fa_cons r88_6 (fa_cons r88_7 (fa_cons r88_8 (fa_cons r88_9 (fa_cons r88_10 fa_nil)))))))))))
theorem d88 : Dead 135 75 (fun k => k = 1) p88 := dead_of (by decide) (closed_of Hd88 G88 L88 (Or.inr R88)) _ (fun k h => h) hT1
theorem Hd94 : Head 135 75 1 false p94 PR94 460 485 0 U94 125 3972 53794 972 := head_ok h94
theorem G94 : ∀ r < 840, RingOK PR94 460 485 U94 r := rings_all (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_0) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_32) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_50) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_120) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_144) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_176) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_194) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_244) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_266) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_295) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_303) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_346) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_398) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_415) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_440) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_494) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_534) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_560) (rings_cat (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_680) (gapC_ok Hd94.hk Hd94.hG Hd94.hU (by decide) g94_789))))))))))))))))))))
theorem L94 : Good NB (ruleL PR94 460 485 75) ⟨U94,0,485-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd94.hk Hd94.hG (by decide) (by decide) Hd94.hU (by decide) (by decide +kernel) (fa_cons l94_0 fa_nil)
theorem R94 : Good NF (ruleR PR94 460 485 75 400) ⟨U94,125,972,3972⟩ := right_ok (B := 11) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29], 2013265919), ([29, 29, 29, 27, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29, 27, 29, 29], 1610612735), ([29, 29, 29, 27, 29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27], 2147483647)]) Hd94.hk Hd94.hG (by decide) (by decide) Hd94.hU Hd94.hu (by decide) Hd94.hy (by decide +kernel) (fa_cons r94_0 (fa_cons r94_1 (fa_cons r94_2 (fa_cons r94_3 (fa_cons r94_4 (fa_cons r94_5 (fa_cons r94_6 (fa_cons r94_7 (fa_cons r94_8 (fa_cons r94_9 (fa_cons r94_10 (fa_cons r94_11 fa_nil))))))))))))
theorem d94 : Dead 135 75 (fun k => k = 1) p94 := dead_of (by decide) (closed_of Hd94 G94 L94 (Or.inr R94)) _ (fun k h => h) hT1
theorem d100 : Dead 135 75 (fun k => k = 1) p100 := dead_of (by decide) (small_ok (by decide) (by decide) s100) _ (fun k h => h) hT1
theorem d106 : Dead 135 75 (fun k => k = 1) p106 := deadC_ok (by decide) (by decide) s106 _ hT1
theorem Hd112 : Head 135 75 1 false p112 PR112 460 459 0 U112 150 1046 53287 1913 := head_ok h112
theorem G112 : ∀ r < 840, RingOK PR112 460 459 U112 r := rings_all (rings_cat (gapC_ok Hd112.hk Hd112.hG Hd112.hU (by decide) g112_0) (rings_cat (gapC_ok Hd112.hk Hd112.hG Hd112.hU (by decide) g112_294) (gapC_ok Hd112.hk Hd112.hG Hd112.hU (by decide) g112_639)))
theorem L112 : Good NB (ruleL PR112 460 459 75) ⟨U112,0,459-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd112.hk Hd112.hG (by decide) (by decide) Hd112.hU (by decide) (by decide +kernel) (fa_cons l112_0 fa_nil)
theorem R112 : Good NF (ruleR PR112 460 459 75 400) ⟨U112,150,1913,1046⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd112.hk Hd112.hG (by decide) (by decide) Hd112.hU Hd112.hu (by decide) Hd112.hy (by decide +kernel) (fa_cons r112_0 fa_nil)
theorem d112 : Dead 135 75 (fun k => k = 1) p112 := dead_of (by decide) (closed_of Hd112 G112 L112 (Or.inr R112)) _ (fun k h => h) hT1
theorem Hd118 : Head 135 75 1 false p118 PR118 460 496 0 U118 225 1272 53885 1352 := head_ok h118
theorem G118 : ∀ r < 840, RingOK PR118 460 496 U118 r := rings_all (rings_cat (gapC_ok Hd118.hk Hd118.hG Hd118.hU (by decide) g118_0) (rings_cat (gapC_ok Hd118.hk Hd118.hG Hd118.hU (by decide) g118_80) (rings_cat (gapC_ok Hd118.hk Hd118.hG Hd118.hU (by decide) g118_242) (rings_cat (gapC_ok Hd118.hk Hd118.hG Hd118.hU (by decide) g118_360) (rings_cat (gapC_ok Hd118.hk Hd118.hG Hd118.hU (by decide) g118_420) (rings_cat (gapC_ok Hd118.hk Hd118.hG Hd118.hU (by decide) g118_512) (gapC_ok Hd118.hk Hd118.hG Hd118.hU (by decide) g118_614)))))))
theorem L118 : Good NB (ruleL PR118 460 496 75) ⟨U118,0,496-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd118.hk Hd118.hG (by decide) (by decide) Hd118.hU (by decide) (by decide +kernel) (fa_cons l118_0 fa_nil)
theorem R118 : Good NF (ruleR PR118 460 496 75 400) ⟨U118,225,1352,1272⟩ := right_ok (B := 13) (ps := [([], 2080374783), ([26], 1610612735), ([26, 29], 1610612735), ([26, 29, 29], 1476395007), ([26, 29, 29, 29], 2013265919), ([26, 29, 29, 29, 27], 1610612735), ([26, 29, 29, 29, 27, 29], 1610612735), ([26, 29, 29, 29, 27, 29, 29], 1610612735), ([26, 29, 29, 29, 27, 29, 29, 29], 2147483647), ([26, 29, 29, 27], 1610612735), ([26, 29, 29, 27, 29], 1610612735), ([26, 29, 29, 27, 29, 29], 1610612735), ([26, 29, 29, 27, 29, 29, 29], 2013265919), ([26, 29, 29, 27, 29, 29, 29, 27], 1610612735), ([26, 29, 29, 27, 29, 29, 29, 27, 29], 1610612735), ([26, 29, 29, 27, 29, 29, 29, 27, 29, 29], 1610612735), ([26, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29], 2013265919), ([26, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27], 1610612735), ([26, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 29], 2147483647)]) Hd118.hk Hd118.hG (by decide) (by decide) Hd118.hU Hd118.hu (by decide) Hd118.hy (by decide +kernel) (fa_cons r118_0 (fa_cons r118_1 (fa_cons r118_2 (fa_cons r118_3 (fa_cons r118_4 (fa_cons r118_5 (fa_cons r118_6 (fa_cons r118_7 (fa_cons r118_8 (fa_cons r118_9 (fa_cons r118_10 (fa_cons r118_11 (fa_cons r118_12 (fa_cons r118_13 (fa_cons r118_14 (fa_cons r118_15 (fa_cons r118_16 (fa_cons r118_17 (fa_cons r118_18 fa_nil)))))))))))))))))))
theorem d118 : Dead 135 75 (fun k => k = 1) p118 := dead_of (by decide) (closed_of Hd118 G118 L118 (Or.inr R118)) _ (fun k h => h) hT1
theorem d124 : Dead 135 75 (fun k => k = 1) p124 := dead_of (by decide) (small_ok (by decide) (by decide) s124) _ (fun k h => h) hT1
theorem Hd130 : Head 135 75 1 false p130 PR130 460 441 0 U130 75 2462 50743 4439 := head_ok h130
theorem G130 : ∀ r < 840, RingOK PR130 460 441 U130 r := rings_all (rings_cat (gapC_ok Hd130.hk Hd130.hG Hd130.hU (by decide) g130_0) (gapC_ok Hd130.hk Hd130.hG Hd130.hU (by decide) g130_496))
theorem L130 : Good NB (ruleL PR130 460 441 75) ⟨U130,0,441-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd130.hk Hd130.hG (by decide) (by decide) Hd130.hU (by decide) (by decide +kernel) (fa_cons l130_0 fa_nil)
theorem R130 : Good NF (ruleR PR130 460 441 75 400) ⟨U130,75,4439,2462⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd130.hk Hd130.hG (by decide) (by decide) Hd130.hU Hd130.hu (by decide) Hd130.hy (by decide +kernel) (fa_cons r130_0 fa_nil)
theorem d130 : Dead 135 75 (fun k => k = 1) p130 := dead_of (by decide) (closed_of Hd130 G130 L130 (Or.inr R130)) _ (fun k h => h) hT1
theorem d136 : Dead 135 75 (fun k => k = 1) p136 := deadC_ok (by decide) (by decide) s136 _ hT1
theorem Hd142 : Head 135 75 1 false p142 PR142 460 457 0 U142 225 3720 52050 1768 := head_ok h142
theorem G142 : ∀ r < 840, RingOK PR142 460 457 U142 r := rings_all (rings_cat (gapC_ok Hd142.hk Hd142.hG Hd142.hU (by decide) g142_0) (gapC_ok Hd142.hk Hd142.hG Hd142.hU (by decide) g142_398))
theorem L142 : Good NB (ruleL PR142 460 457 75) ⟨U142,0,457-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd142.hk Hd142.hG (by decide) (by decide) Hd142.hU (by decide) (by decide +kernel) (fa_cons l142_0 fa_nil)
theorem R142 : Good NF (ruleR PR142 460 457 75 400) ⟨U142,225,1768,3720⟩ := right_ok (B := 4) (ps := [([], 2080374783), ([26], 1610612735), ([26, 29], 1610612735), ([26, 29, 29], 2013265919), ([26, 29, 29, 27], 2147483647)]) Hd142.hk Hd142.hG (by decide) (by decide) Hd142.hU Hd142.hu (by decide) Hd142.hy (by decide +kernel) (fa_cons r142_0 (fa_cons r142_1 (fa_cons r142_2 (fa_cons r142_3 (fa_cons r142_4 fa_nil)))))
theorem d142 : Dead 135 75 (fun k => k = 1) p142 := dead_of (by decide) (closed_of Hd142 G142 L142 (Or.inr R142)) _ (fun k h => h) hT1
theorem d148 : Dead 135 75 (fun k => k = 1) p148 := deadC_ok (by decide) (by decide) s148 _ hT1
theorem Hd154 : Head 135 75 1 false p154 PR154 460 495 0 U154 75 2718 50437 3419 := head_ok h154
theorem G154 : ∀ r < 840, RingOK PR154 460 495 U154 r := rings_all (rings_cat (gapC_ok Hd154.hk Hd154.hG Hd154.hU (by decide) g154_0) (gapC_ok Hd154.hk Hd154.hG Hd154.hU (by decide) g154_511))
theorem L154 : Good NB (ruleL PR154 460 495 75) ⟨U154,0,495-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd154.hk Hd154.hG (by decide) (by decide) Hd154.hU (by decide) (by decide +kernel) (fa_cons l154_0 fa_nil)
theorem R154 : Good NF (ruleR PR154 460 495 75 400) ⟨U154,75,3419,2718⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd154.hk Hd154.hG (by decide) (by decide) Hd154.hU Hd154.hu (by decide) Hd154.hy (by decide +kernel) (fa_cons r154_0 fa_nil)
theorem d154 : Dead 135 75 (fun k => k = 1) p154 := dead_of (by decide) (closed_of Hd154 G154 L154 (Or.inr R154)) _ (fun k h => h) hT1
theorem Hd160 : Head 135 75 1 false p160 PR160 460 478 0 U160 250 3000 53452 847 := head_ok h160
theorem G160 : ∀ r < 840, RingOK PR160 460 478 U160 r := rings_all (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_0) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_30) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_54) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_74) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_84) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_132) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_170) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_192) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_246) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_270) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_302) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_319) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_372) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_422) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_446) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_494) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_518) (rings_cat (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_540) (gapC_ok Hd160.hk Hd160.hG Hd160.hU (by decide) g160_590)))))))))))))))))))
theorem L160 : Good NB (ruleL PR160 460 478 75) ⟨U160,0,478-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd160.hk Hd160.hG (by decide) (by decide) Hd160.hU (by decide) (by decide +kernel) (fa_cons l160_0 fa_nil)
theorem R160 : Good NF (ruleR PR160 460 478 75 400) ⟨U160,250,847,3000⟩ := right_ok (B := 10) (ps := [([], 1543503871), ([26], 1610612735), ([26, 29], 1610612735), ([26, 29, 29], 1610612735), ([26, 29, 29, 29], 2013265919), ([26, 29, 29, 29, 27], 1610612735), ([26, 29, 29, 29, 27, 29], 1610612735), ([26, 29, 29, 29, 27, 29, 29], 1610612735), ([26, 29, 29, 29, 27, 29, 29, 29], 2013265919), ([26, 29, 29, 29, 27, 29, 29, 29, 27], 1610612735), ([26, 29, 29, 29, 27, 29, 29, 29, 27, 29], 2147483647), ([29], 1409286143), ([29, 27], 2013265919), ([29, 27, 27], 2147483647), ([29, 26], 1610612735), ([29, 26, 29], 1610612735), ([29, 26, 29, 29], 2147483647), ([29, 29], 2013265919), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 2147483647)]) Hd160.hk Hd160.hG (by decide) (by decide) Hd160.hU Hd160.hu (by decide) Hd160.hy (by decide +kernel) (fa_cons r160_0 (fa_cons r160_1 (fa_cons r160_2 (fa_cons r160_3 (fa_cons r160_4 (fa_cons r160_5 (fa_cons r160_6 (fa_cons r160_7 (fa_cons r160_8 (fa_cons r160_9 (fa_cons r160_10 (fa_cons r160_11 (fa_cons r160_12 (fa_cons r160_13 (fa_cons r160_14 (fa_cons r160_15 (fa_cons r160_16 (fa_cons r160_17 (fa_cons r160_18 (fa_cons r160_19 fa_nil))))))))))))))))))))
theorem d160 : Dead 135 75 (fun k => k = 1) p160 := dead_of (by decide) (closed_of Hd160 G160 L160 (Or.inr R160)) _ (fun k h => h) hT1
theorem d166 : Dead 135 75 (fun k => k = 1) p166 := deadC_ok (by decide) (by decide) s166 _ hT1
theorem Hd172 : Head 135 75 1 false p172 PR172 460 502 0 U172 75 3438 51833 2030 := head_ok h172
theorem G172 : ∀ r < 840, RingOK PR172 460 502 U172 r := rings_all (rings_cat (gapC_ok Hd172.hk Hd172.hG Hd172.hU (by decide) g172_0) (rings_cat (gapC_ok Hd172.hk Hd172.hG Hd172.hU (by decide) g172_263) (gapC_ok Hd172.hk Hd172.hG Hd172.hU (by decide) g172_512)))
theorem L172 : Good NB (ruleL PR172 460 502 75) ⟨U172,0,502-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd172.hk Hd172.hG (by decide) (by decide) Hd172.hU (by decide) (by decide +kernel) (fa_cons l172_0 fa_nil)
theorem R172 : Good NF (ruleR PR172 460 502 75 400) ⟨U172,75,2030,3438⟩ := right_ok (B := 6) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2013265919), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29], 2147483647)]) Hd172.hk Hd172.hG (by decide) (by decide) Hd172.hU Hd172.hu (by decide) Hd172.hy (by decide +kernel) (fa_cons r172_0 (fa_cons r172_1 (fa_cons r172_2 (fa_cons r172_3 (fa_cons r172_4 (fa_cons r172_5 (fa_cons r172_6 fa_nil)))))))
theorem d172 : Dead 135 75 (fun k => k = 1) p172 := dead_of (by decide) (closed_of Hd172 G172 L172 (Or.inr R172)) _ (fun k h => h) hT1
theorem Hd178 : Head 135 75 1 false p178 PR178 460 514 0 U178 75 1158 51858 2017 := head_ok h178
theorem G178 : ∀ r < 840, RingOK PR178 460 514 U178 r := rings_all (rings_cat (gapC_ok Hd178.hk Hd178.hG Hd178.hU (by decide) g178_0) (rings_cat (gapC_ok Hd178.hk Hd178.hG Hd178.hU (by decide) g178_212) (gapC_ok Hd178.hk Hd178.hG Hd178.hU (by decide) g178_735)))
theorem L178 : Good NB (ruleL PR178 460 514 75) ⟨U178,0,514-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd178.hk Hd178.hG (by decide) (by decide) Hd178.hU (by decide) (by decide +kernel) (fa_cons l178_0 fa_nil)
theorem R178 : Good NF (ruleR PR178 460 514 75 400) ⟨U178,75,2017,1158⟩ := right_ok (B := 1) (ps := [([], 1610612735), ([29], 2147483647)]) Hd178.hk Hd178.hG (by decide) (by decide) Hd178.hU Hd178.hu (by decide) Hd178.hy (by decide +kernel) (fa_cons r178_0 (fa_cons r178_1 fa_nil))
theorem d178 : Dead 135 75 (fun k => k = 1) p178 := dead_of (by decide) (closed_of Hd178 G178 L178 (Or.inr R178)) _ (fun k h => h) hT1
theorem d184 : Dead 135 75 (fun k => k = 1) p184 := dead_of (by decide) (small_ok (by decide) (by decide) s184) _ (fun k h => h) hT1
theorem d190 : Dead 135 75 (fun k => k = 1) p190 := dead_of (by decide) (small_ok (by decide) (by decide) s190) _ (fun k h => h) hT1
theorem Hd196 : Head 135 75 1 false p196 PR196 460 505 0 U196 50 1016 53014 1772 := head_ok h196
theorem G196 : ∀ r < 840, RingOK PR196 460 505 U196 r := rings_all (rings_cat (gapC_ok Hd196.hk Hd196.hG Hd196.hU (by decide) g196_0) (rings_cat (gapC_ok Hd196.hk Hd196.hG Hd196.hU (by decide) g196_194) (rings_cat (gapC_ok Hd196.hk Hd196.hG Hd196.hU (by decide) g196_427) (gapC_ok Hd196.hk Hd196.hG Hd196.hU (by decide) g196_838))))
theorem L196 : Good NB (ruleL PR196 460 505 75) ⟨U196,0,505-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd196.hk Hd196.hG (by decide) (by decide) Hd196.hU (by decide) (by decide +kernel) (fa_cons l196_0 fa_nil)
theorem R196 : Good NF (ruleR PR196 460 505 75 400) ⟨U196,50,1772,1016⟩ := right_ok (B := 10) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1476395007), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 27, 29, 29, 29, 27], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29, 29], 2013265919), ([29, 29, 27, 29, 29, 29, 27, 29, 29, 27], 2147483647), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29], 1610612735), ([29, 29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 29, 27, 29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29, 29, 29, 27, 29], 2147483647)]) Hd196.hk Hd196.hG (by decide) (by decide) Hd196.hU Hd196.hu (by decide) Hd196.hy (by decide +kernel) (fa_cons r196_0 (fa_cons r196_1 (fa_cons r196_2 (fa_cons r196_3 (fa_cons r196_4 (fa_cons r196_5 (fa_cons r196_6 (fa_cons r196_7 (fa_cons r196_8 (fa_cons r196_9 (fa_cons r196_10 (fa_cons r196_11 (fa_cons r196_12 (fa_cons r196_13 (fa_cons r196_14 (fa_cons r196_15 (fa_cons r196_16 (fa_cons r196_17 fa_nil))))))))))))))))))
theorem d196 : Dead 135 75 (fun k => k = 1) p196 := dead_of (by decide) (closed_of Hd196 G196 L196 (Or.inr R196)) _ (fun k h => h) hT1
theorem d202 : Dead 135 75 (fun k => 2 ≤ k) p202 := dead_of (by decide) (small_ok (by decide) (by decide) s202) _ (fun k h => h) hT2
theorem d208 : Dead 135 75 (fun k => 2 ≤ k) p208 := dead_of (by decide) (small_ok (by decide) (by decide) s208) _ (fun k h => h) hT2
theorem Hd214 : Head 135 75 2 true p214 PR214 460 360 0 U214 100 4010 52595 1486 := head_ok h214
theorem G214 : ∀ r < 840, RingOK PR214 460 360 U214 r := rings_all (rings_cat (gapC_ok Hd214.hk Hd214.hG Hd214.hU (by decide) g214_0) (rings_cat (gapC_ok Hd214.hk Hd214.hG Hd214.hU (by decide) g214_291) (gapC_ok Hd214.hk Hd214.hG Hd214.hU (by decide) g214_650)))
theorem L214 : Good NB (ruleL PR214 460 360 75) ⟨U214,0,360-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd214.hk Hd214.hG (by decide) (by decide) Hd214.hU (by decide) (by decide +kernel) (fa_cons l214_0 fa_nil)
theorem R214 : Good NF (ruleR PR214 460 360 75 400) ⟨U214,100,1486,4010⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd214.hk Hd214.hG (by decide) (by decide) Hd214.hU Hd214.hu (by decide) Hd214.hy (by decide +kernel) (fa_cons r214_0 fa_nil)
theorem d214 : Dead 135 75 (fun k => 2 ≤ k) p214 := dead_of (by decide) (closed_of Hd214 G214 L214 (Or.inr R214)) _ (fun k h => h) hT2
theorem Hd220 : Head 135 75 2 true p220 PR220 460 396 0 U220 125 3768 52512 2101 := head_ok h220
theorem G220 : ∀ r < 840, RingOK PR220 460 396 U220 r := rings_all (rings_cat (gapC_ok Hd220.hk Hd220.hG Hd220.hU (by decide) g220_0) (gapC_ok Hd220.hk Hd220.hG Hd220.hU (by decide) g220_528))
theorem L220 : Good NB (ruleL PR220 460 396 75) ⟨U220,0,396-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd220.hk Hd220.hG (by decide) (by decide) Hd220.hU (by decide) (by decide +kernel) (fa_cons l220_0 fa_nil)
theorem R220 : Good NF (ruleR PR220 460 396 75 400) ⟨U220,125,2101,3768⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd220.hk Hd220.hG (by decide) (by decide) Hd220.hU Hd220.hu (by decide) Hd220.hy (by decide +kernel) (fa_cons r220_0 fa_nil)
theorem d220 : Dead 135 75 (fun k => 2 ≤ k) p220 := dead_of (by decide) (closed_of Hd220 G220 L220 (Or.inr R220)) _ (fun k h => h) hT2
theorem Hd226 : Head 135 75 2 true p226 PR226 460 386 0 U226 100 750 53053 1080 := head_ok h226
theorem G226 : ∀ r < 840, RingOK PR226 460 386 U226 r := rings_all (rings_cat (gapC_ok Hd226.hk Hd226.hG Hd226.hU (by decide) g226_0) (rings_cat (gapC_ok Hd226.hk Hd226.hG Hd226.hU (by decide) g226_264) (gapC_ok Hd226.hk Hd226.hG Hd226.hU (by decide) g226_530)))
theorem L226 : Good NB (ruleL PR226 460 386 75) ⟨U226,0,386-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd226.hk Hd226.hG (by decide) (by decide) Hd226.hU (by decide) (by decide +kernel) (fa_cons l226_0 fa_nil)
theorem R226 : Good NF (ruleR PR226 460 386 75 400) ⟨U226,100,1080,750⟩ := right_ok (B := 2) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2147483647)]) Hd226.hk Hd226.hG (by decide) (by decide) Hd226.hU Hd226.hu (by decide) Hd226.hy (by decide +kernel) (fa_cons r226_0 (fa_cons r226_1 (fa_cons r226_2 fa_nil)))
theorem d226 : Dead 135 75 (fun k => 2 ≤ k) p226 := dead_of (by decide) (closed_of Hd226 G226 L226 (Or.inr R226)) _ (fun k h => h) hT2
theorem d232 : Dead 135 75 (fun k => 2 ≤ k) p232 := dead_of (by decide) (small_ok (by decide) (by decide) s232) _ (fun k h => h) hT2
theorem Hd238 : Head 135 75 2 true p238 PR238 460 406 0 U238 75 1250 53351 1742 := head_ok h238
theorem G238 : ∀ r < 840, RingOK PR238 460 406 U238 r := rings_all (rings_cat (gapC_ok Hd238.hk Hd238.hG Hd238.hU (by decide) g238_0) (rings_cat (gapC_ok Hd238.hk Hd238.hG Hd238.hU (by decide) g238_270) (gapC_ok Hd238.hk Hd238.hG Hd238.hU (by decide) g238_564)))
theorem L238 : Good NB (ruleL PR238 460 406 75) ⟨U238,0,406-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd238.hk Hd238.hG (by decide) (by decide) Hd238.hU (by decide) (by decide +kernel) (fa_cons l238_0 fa_nil)
theorem R238 : Good NF (ruleR PR238 460 406 75 400) ⟨U238,75,1742,1250⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd238.hk Hd238.hG (by decide) (by decide) Hd238.hU Hd238.hu (by decide) Hd238.hy (by decide +kernel) (fa_cons r238_0 fa_nil)
theorem d238 : Dead 135 75 (fun k => 2 ≤ k) p238 := dead_of (by decide) (closed_of Hd238 G238 L238 (Or.inr R238)) _ (fun k h => h) hT2
theorem Hd244 : Head 135 75 2 true p244 PR244 460 359 0 U244 75 3806 51318 3681 := head_ok h244
theorem G244 : ∀ r < 840, RingOK PR244 460 359 U244 r := rings_all (rings_cat (gapC_ok Hd244.hk Hd244.hG Hd244.hU (by decide) g244_0) (gapC_ok Hd244.hk Hd244.hG Hd244.hU (by decide) g244_560))
theorem L244 : Good NB (ruleL PR244 460 359 75) ⟨U244,0,359-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd244.hk Hd244.hG (by decide) (by decide) Hd244.hU (by decide) (by decide +kernel) (fa_cons l244_0 fa_nil)
theorem R244 : Good NF (ruleR PR244 460 359 75 400) ⟨U244,75,3681,3806⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd244.hk Hd244.hG (by decide) (by decide) Hd244.hU Hd244.hu (by decide) Hd244.hy (by decide +kernel) (fa_cons r244_0 fa_nil)
theorem d244 : Dead 135 75 (fun k => 2 ≤ k) p244 := dead_of (by decide) (closed_of Hd244 G244 L244 (Or.inr R244)) _ (fun k h => h) hT2
theorem Hd250 : Head 135 75 2 true p250 PR250 460 350 0 U250 75 800 51189 3792 := head_ok h250
theorem G250 : ∀ r < 840, RingOK PR250 460 350 U250 r := rings_all (gapC_ok Hd250.hk Hd250.hG Hd250.hU (by decide) g250_0)
theorem L250 : Good NB (ruleL PR250 460 350 75) ⟨U250,0,350-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd250.hk Hd250.hG (by decide) (by decide) Hd250.hU (by decide) (by decide +kernel) (fa_cons l250_0 fa_nil)
theorem R250 : Good NF (ruleR PR250 460 350 75 400) ⟨U250,75,3792,800⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd250.hk Hd250.hG (by decide) (by decide) Hd250.hU Hd250.hu (by decide) Hd250.hy (by decide +kernel) (fa_cons r250_0 fa_nil)
theorem d250 : Dead 135 75 (fun k => 2 ≤ k) p250 := dead_of (by decide) (closed_of Hd250 G250 L250 (Or.inr R250)) _ (fun k h => h) hT2
theorem d256 : Dead 135 75 (fun k => 2 ≤ k) p256 := deadC_ok (by decide) (by decide) s256 _ hT2
theorem Hd262 : Head 135 75 2 true p262 PR262 460 365 0 U262 300 360 50965 4046 := head_ok h262
theorem G262 : ∀ r < 840, RingOK PR262 460 365 U262 r := rings_all (gapC_ok Hd262.hk Hd262.hG Hd262.hU (by decide) g262_0)
theorem L262 : Good NB (ruleL PR262 460 365 75) ⟨U262,0,365-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd262.hk Hd262.hG (by decide) (by decide) Hd262.hU (by decide) (by decide +kernel) (fa_cons l262_0 fa_nil)
theorem R262 : Good NF (ruleR PR262 460 365 75 400) ⟨U262,300,4046,360⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd262.hk Hd262.hG (by decide) (by decide) Hd262.hU Hd262.hu (by decide) Hd262.hy (by decide +kernel) (fa_cons r262_0 fa_nil)
theorem d262 : Dead 135 75 (fun k => 2 ≤ k) p262 := dead_of (by decide) (closed_of Hd262 G262 L262 (Or.inr R262)) _ (fun k h => h) hT2
theorem d268 : Dead 135 75 (fun k => 2 ≤ k) p268 := dead_of (by decide) (small_ok (by decide) (by decide) s268) _ (fun k h => h) hT2
theorem Hd274 : Head 135 75 2 true p274 PR274 460 356 0 U274 175 558 51458 2615 := head_ok h274
theorem G274 : ∀ r < 840, RingOK PR274 460 356 U274 r := rings_all (gapC_ok Hd274.hk Hd274.hG Hd274.hU (by decide) g274_0)
theorem L274 : Good NB (ruleL PR274 460 356 75) ⟨U274,0,356-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd274.hk Hd274.hG (by decide) (by decide) Hd274.hU (by decide) (by decide +kernel) (fa_cons l274_0 fa_nil)
theorem R274 : Good NF (ruleR PR274 460 356 75 400) ⟨U274,175,2615,558⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd274.hk Hd274.hG (by decide) (by decide) Hd274.hU Hd274.hu (by decide) Hd274.hy (by decide +kernel) (fa_cons r274_0 fa_nil)
theorem d274 : Dead 135 75 (fun k => 2 ≤ k) p274 := dead_of (by decide) (closed_of Hd274 G274 L274 (Or.inr R274)) _ (fun k h => h) hT2
theorem Hd280 : Head 135 75 2 true p280 PR280 460 358 0 U280 50 2696 51873 2664 := head_ok h280
theorem G280 : ∀ r < 840, RingOK PR280 460 358 U280 r := rings_all (gapC_ok Hd280.hk Hd280.hG Hd280.hU (by decide) g280_0)
theorem L280 : Good NB (ruleL PR280 460 358 75) ⟨U280,0,358-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd280.hk Hd280.hG (by decide) (by decide) Hd280.hU (by decide) (by decide +kernel) (fa_cons l280_0 fa_nil)
theorem R280 : Good NF (ruleR PR280 460 358 75 400) ⟨U280,50,2664,2696⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd280.hk Hd280.hG (by decide) (by decide) Hd280.hU Hd280.hu (by decide) Hd280.hy (by decide +kernel) (fa_cons r280_0 fa_nil)
theorem d280 : Dead 135 75 (fun k => 2 ≤ k) p280 := dead_of (by decide) (closed_of Hd280 G280 L280 (Or.inr R280)) _ (fun k h => h) hT2
theorem Hd286 : Head 135 75 2 true p286 PR286 460 348 0 U286 75 4142 52934 2043 := head_ok h286
theorem G286 : ∀ r < 840, RingOK PR286 460 348 U286 r := rings_all (rings_cat (gapC_ok Hd286.hk Hd286.hG Hd286.hU (by decide) g286_0) (gapC_ok Hd286.hk Hd286.hG Hd286.hU (by decide) g286_593))
theorem L286 : Good NB (ruleL PR286 460 348 75) ⟨U286,0,348-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd286.hk Hd286.hG (by decide) (by decide) Hd286.hU (by decide) (by decide +kernel) (fa_cons l286_0 fa_nil)
theorem R286 : Good NF (ruleR PR286 460 348 75 400) ⟨U286,75,2043,4142⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd286.hk Hd286.hG (by decide) (by decide) Hd286.hU Hd286.hu (by decide) Hd286.hy (by decide +kernel) (fa_cons r286_0 fa_nil)
theorem d286 : Dead 135 75 (fun k => 2 ≤ k) p286 := dead_of (by decide) (closed_of Hd286 G286 L286 (Or.inr R286)) _ (fun k h => h) hT2
theorem d292 : Dead 135 75 (fun k => 2 ≤ k) p292 := deadC_ok (by decide) (by decide) s292 _ hT2
theorem Hd298 : Head 135 75 2 true p298 PR298 460 413 0 U298 250 1926 53244 943 := head_ok h298
theorem G298 : ∀ r < 840, RingOK PR298 460 413 U298 r := rings_all (rings_cat (gapC_ok Hd298.hk Hd298.hG Hd298.hU (by decide) g298_0) (rings_cat (gapC_ok Hd298.hk Hd298.hG Hd298.hU (by decide) g298_152) (rings_cat (gapC_ok Hd298.hk Hd298.hG Hd298.hU (by decide) g298_372) (gapC_ok Hd298.hk Hd298.hG Hd298.hU (by decide) g298_568))))
theorem L298 : Good NB (ruleL PR298 460 413 75) ⟨U298,0,413-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd298.hk Hd298.hG (by decide) (by decide) Hd298.hU (by decide) (by decide +kernel) (fa_cons l298_0 fa_nil)
theorem R298 : Good NF (ruleR PR298 460 413 75 400) ⟨U298,250,943,1926⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd298.hk Hd298.hG (by decide) (by decide) Hd298.hU Hd298.hu (by decide) Hd298.hy (by decide +kernel) (fa_cons r298_0 fa_nil)
theorem d298 : Dead 135 75 (fun k => 2 ≤ k) p298 := dead_of (by decide) (closed_of Hd298 G298 L298 (Or.inr R298)) _ (fun k h => h) hT2
theorem d304 : Dead 135 75 (fun k => 2 ≤ k) p304 := dead_of (by decide) (small_ok (by decide) (by decide) s304) _ (fun k h => h) hT2
theorem d310 : Dead 135 75 (fun k => 2 ≤ k) p310 := deadC_ok (by decide) (by decide) s310 _ hT2
theorem Hd316 : Head 135 75 2 true p316 PR316 460 378 0 U316 125 996 53663 914 := head_ok h316
theorem G316 : ∀ r < 840, RingOK PR316 460 378 U316 r := rings_all (rings_cat (gapC_ok Hd316.hk Hd316.hG Hd316.hU (by decide) g316_0) (rings_cat (gapC_ok Hd316.hk Hd316.hG Hd316.hU (by decide) g316_302) (gapC_ok Hd316.hk Hd316.hG Hd316.hU (by decide) g316_568)))
theorem L316 : Good NB (ruleL PR316 460 378 75) ⟨U316,0,378-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd316.hk Hd316.hG (by decide) (by decide) Hd316.hU (by decide) (by decide +kernel) (fa_cons l316_0 fa_nil)
theorem R316 : Good NF (ruleR PR316 460 378 75 400) ⟨U316,125,914,996⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd316.hk Hd316.hG (by decide) (by decide) Hd316.hU Hd316.hu (by decide) Hd316.hy (by decide +kernel) (fa_cons r316_0 fa_nil)
theorem d316 : Dead 135 75 (fun k => 2 ≤ k) p316 := dead_of (by decide) (closed_of Hd316 G316 L316 (Or.inr R316)) _ (fun k h => h) hT2
end N7
