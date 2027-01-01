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
theorem d1 : Dead 135 75 (fun k => k = 1) p1 := deadC_ok (by decide) (by decide) s1 _ hT1
theorem Hd7 : Head 135 75 1 false p7 PR7 460 442 0 U7 125 1862 53055 1668 := head_ok h7
theorem G7 : ∀ r < 840, RingOK PR7 460 442 U7 r := rings_all (rings_cat (gapC_ok Hd7.hk Hd7.hG Hd7.hU (by decide) g7_0) (gapC_ok Hd7.hk Hd7.hG Hd7.hU (by decide) g7_410))
theorem L7 : Good NB (ruleL PR7 460 442 75) ⟨U7,0,442-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd7.hk Hd7.hG (by decide) (by decide) Hd7.hU (by decide) (by decide +kernel) (fa_cons l7_0 fa_nil)
theorem R7 : Good NF (ruleR PR7 460 442 75 400) ⟨U7,125,1668,1862⟩ := right_ok (B := 1) (ps := [([], 2013265919), ([27], 2147483647)]) Hd7.hk Hd7.hG (by decide) (by decide) Hd7.hU Hd7.hu (by decide) Hd7.hy (by decide +kernel) (fa_cons r7_0 (fa_cons r7_1 fa_nil))
theorem d7 : Dead 135 75 (fun k => k = 1) p7 := dead_of (by decide) (closed_of Hd7 G7 L7 (Or.inr R7)) _ (fun k h => h) hT1
theorem Hd13 : Head 135 75 1 false p13 PR13 460 526 0 U13 75 3968 52336 1551 := head_ok h13
theorem G13 : ∀ r < 840, RingOK PR13 460 526 U13 r := rings_all (rings_cat (gapC_ok Hd13.hk Hd13.hG Hd13.hU (by decide) g13_0) (rings_cat (gapC_ok Hd13.hk Hd13.hG Hd13.hU (by decide) g13_316) (gapC_ok Hd13.hk Hd13.hG Hd13.hU (by decide) g13_552)))
theorem L13 : Good NB (ruleL PR13 460 526 75) ⟨U13,0,526-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd13.hk Hd13.hG (by decide) (by decide) Hd13.hU (by decide) (by decide +kernel) (fa_cons l13_0 fa_nil)
theorem R13 : Good NF (ruleR PR13 460 526 75 400) ⟨U13,75,1551,3968⟩ := right_ok (B := 2) (ps := [([], 1602224127), ([23], 2145386495), ([23, 21], 2147483647), ([29], 1476395007), ([29, 27], 2147483647), ([29, 29], 2147483647)]) Hd13.hk Hd13.hG (by decide) (by decide) Hd13.hU Hd13.hu (by decide) Hd13.hy (by decide +kernel) (fa_cons r13_0 (fa_cons r13_1 (fa_cons r13_2 (fa_cons r13_3 (fa_cons r13_4 (fa_cons r13_5 fa_nil))))))
theorem d13 : Dead 135 75 (fun k => k = 1) p13 := dead_of (by decide) (closed_of Hd13 G13 L13 (Or.inr R13)) _ (fun k h => h) hT1
theorem Hd19 : Head 135 75 1 false p19 PR19 460 476 0 U19 75 4010 51508 2329 := head_ok h19
theorem G19 : ∀ r < 840, RingOK PR19 460 476 U19 r := rings_all (rings_cat (gapC_ok Hd19.hk Hd19.hG Hd19.hU (by decide) g19_0) (gapC_ok Hd19.hk Hd19.hG Hd19.hU (by decide) g19_412))
theorem L19 : Good NB (ruleL PR19 460 476 75) ⟨U19,0,476-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd19.hk Hd19.hG (by decide) (by decide) Hd19.hU (by decide) (by decide +kernel) (fa_cons l19_0 fa_nil)
theorem R19 : Good NF (ruleR PR19 460 476 75 400) ⟨U19,75,2329,4010⟩ := right_ok (B := 8) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29], 1610612735), ([29, 29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 29, 27, 29, 29, 29, 27], 2147483647)]) Hd19.hk Hd19.hG (by decide) (by decide) Hd19.hU Hd19.hu (by decide) Hd19.hy (by decide +kernel) (fa_cons r19_0 (fa_cons r19_1 (fa_cons r19_2 (fa_cons r19_3 (fa_cons r19_4 (fa_cons r19_5 (fa_cons r19_6 (fa_cons r19_7 (fa_cons r19_8 fa_nil)))))))))
theorem d19 : Dead 135 75 (fun k => k = 1) p19 := dead_of (by decide) (closed_of Hd19 G19 L19 (Or.inr R19)) _ (fun k h => h) hT1
theorem Hd25 : Head 135 75 1 false p25 PR25 460 460 0 U25 125 4488 52602 2139 := head_ok h25
theorem G25 : ∀ r < 840, RingOK PR25 460 460 U25 r := rings_all (rings_cat (gapC_ok Hd25.hk Hd25.hG Hd25.hU (by decide) g25_0) (gapC_ok Hd25.hk Hd25.hG Hd25.hU (by decide) g25_456))
theorem L25 : Good NB (ruleL PR25 460 460 75) ⟨U25,0,460-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd25.hk Hd25.hG (by decide) (by decide) Hd25.hU (by decide) (by decide +kernel) (fa_cons l25_0 fa_nil)
theorem R25 : Good NF (ruleR PR25 460 460 75 400) ⟨U25,125,2139,4488⟩ := right_ok (B := 5) (ps := [([], 1610612735), ([29], 2013265919), ([29, 27], 1610612735), ([29, 27, 29], 1610612735), ([29, 27, 29, 29], 2013265919), ([29, 27, 29, 29, 27], 2147483647)]) Hd25.hk Hd25.hG (by decide) (by decide) Hd25.hU Hd25.hu (by decide) Hd25.hy (by decide +kernel) (fa_cons r25_0 (fa_cons r25_1 (fa_cons r25_2 (fa_cons r25_3 (fa_cons r25_4 (fa_cons r25_5 fa_nil))))))
theorem d25 : Dead 135 75 (fun k => k = 1) p25 := dead_of (by decide) (closed_of Hd25 G25 L25 (Or.inr R25)) _ (fun k h => h) hT1
theorem Hd31 : Head 135 75 1 false p31 PR31 460 424 0 U31 75 3728 53603 1562 := head_ok h31
theorem G31 : ∀ r < 840, RingOK PR31 460 424 U31 r := rings_all (rings_cat (gapC_ok Hd31.hk Hd31.hG Hd31.hU (by decide) g31_0) (rings_cat (gapC_ok Hd31.hk Hd31.hG Hd31.hU (by decide) g31_146) (rings_cat (gapC_ok Hd31.hk Hd31.hG Hd31.hU (by decide) g31_254) (rings_cat (gapC_ok Hd31.hk Hd31.hG Hd31.hU (by decide) g31_315) (rings_cat (gapC_ok Hd31.hk Hd31.hG Hd31.hU (by decide) g31_433) (gapC_ok Hd31.hk Hd31.hG Hd31.hU (by decide) g31_568))))))
theorem L31 : Good NB (ruleL PR31 460 424 75) ⟨U31,0,424-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd31.hk Hd31.hG (by decide) (by decide) Hd31.hU (by decide) (by decide +kernel) (fa_cons l31_0 fa_nil)
theorem R31 : Good NF (ruleR PR31 460 424 75 400) ⟨U31,75,1562,3728⟩ := right_ok (B := 8) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29], 1610612735), ([29, 29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 29, 27, 29, 29, 29, 27], 2147483647)]) Hd31.hk Hd31.hG (by decide) (by decide) Hd31.hU Hd31.hu (by decide) Hd31.hy (by decide +kernel) (fa_cons r31_0 (fa_cons r31_1 (fa_cons r31_2 (fa_cons r31_3 (fa_cons r31_4 (fa_cons r31_5 (fa_cons r31_6 (fa_cons r31_7 (fa_cons r31_8 fa_nil)))))))))
theorem d31 : Dead 135 75 (fun k => k = 1) p31 := dead_of (by decide) (closed_of Hd31 G31 L31 (Or.inr R31)) _ (fun k h => h) hT1
theorem Hd37 : Head 135 75 1 false p37 PR37 460 489 0 U37 75 1928 49049 6181 := head_ok h37
theorem G37 : ∀ r < 840, RingOK PR37 460 489 U37 r := rings_all (gapC_ok Hd37.hk Hd37.hG Hd37.hU (by decide) g37_0)
theorem L37 : Good NB (ruleL PR37 460 489 75) ⟨U37,0,489-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd37.hk Hd37.hG (by decide) (by decide) Hd37.hU (by decide) (by decide +kernel) (fa_cons l37_0 fa_nil)
theorem R37 : Good NF (ruleR PR37 460 489 75 400) ⟨U37,75,6181,1928⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd37.hk Hd37.hG (by decide) (by decide) Hd37.hU Hd37.hu (by decide) Hd37.hy (by decide +kernel) (fa_cons r37_0 fa_nil)
theorem d37 : Dead 135 75 (fun k => k = 1) p37 := dead_of (by decide) (closed_of Hd37 G37 L37 (Or.inr R37)) _ (fun k h => h) hT1
theorem d43 : Dead 135 75 (fun k => k = 1) p43 := dead_of (by decide) (small_ok (by decide) (by decide) s43) _ (fun k h => h) hT1
theorem d49 : Dead 135 75 (fun k => k = 1) p49 := deadC_ok (by decide) (by decide) s49 _ hT1
theorem d55 : Dead 135 75 (fun k => k = 1) p55 := deadC_ok (by decide) (by decide) s55 _ hT1
theorem Hd61 : Head 135 75 1 false p61 PR61 460 445 0 U61 75 2618 51868 1938 := head_ok h61
theorem G61 : ∀ r < 840, RingOK PR61 460 445 U61 r := rings_all (rings_cat (gapC_ok Hd61.hk Hd61.hG Hd61.hU (by decide) g61_0) (gapC_ok Hd61.hk Hd61.hG Hd61.hU (by decide) g61_512))
theorem L61 : Good NB (ruleL PR61 460 445 75) ⟨U61,0,445-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd61.hk Hd61.hG (by decide) (by decide) Hd61.hU (by decide) (by decide +kernel) (fa_cons l61_0 fa_nil)
theorem R61 : Good NF (ruleR PR61 460 445 75 400) ⟨U61,75,1938,2618⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd61.hk Hd61.hG (by decide) (by decide) Hd61.hU Hd61.hu (by decide) Hd61.hy (by decide +kernel) (fa_cons r61_0 fa_nil)
theorem d61 : Dead 135 75 (fun k => k = 1) p61 := dead_of (by decide) (closed_of Hd61 G61 L61 (Or.inr R61)) _ (fun k h => h) hT1
theorem d67 : Dead 135 75 (fun k => k = 1) p67 := deadC_ok (by decide) (by decide) s67 _ hT1
theorem Hd73 : Head 135 75 1 false p73 PR73 460 465 0 U73 250 4956 50318 2588 := head_ok h73
theorem G73 : ∀ r < 840, RingOK PR73 460 465 U73 r := rings_all (gapC_ok Hd73.hk Hd73.hG Hd73.hU (by decide) g73_0)
theorem L73 : Good NB (ruleL PR73 460 465 75) ⟨U73,0,465-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd73.hk Hd73.hG (by decide) (by decide) Hd73.hU (by decide) (by decide +kernel) (fa_cons l73_0 fa_nil)
theorem R73 : Good NF (ruleR PR73 460 465 75 400) ⟨U73,250,2588,4956⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd73.hk Hd73.hG (by decide) (by decide) Hd73.hU Hd73.hu (by decide) Hd73.hy (by decide +kernel) (fa_cons r73_0 fa_nil)
theorem d73 : Dead 135 75 (fun k => k = 1) p73 := dead_of (by decide) (closed_of Hd73 G73 L73 (Or.inr R73)) _ (fun k h => h) hT1
theorem Hd79 : Head 135 75 1 false p79 PR79 460 498 0 U79 125 396 51754 1645 := head_ok h79
theorem G79 : ∀ r < 840, RingOK PR79 460 498 U79 r := rings_all (rings_cat (gapC_ok Hd79.hk Hd79.hG Hd79.hU (by decide) g79_0) (rings_cat (gapC_ok Hd79.hk Hd79.hG Hd79.hU (by decide) g79_290) (gapC_ok Hd79.hk Hd79.hG Hd79.hU (by decide) g79_534)))
theorem L79 : Good NB (ruleL PR79 460 498 75) ⟨U79,0,498-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd79.hk Hd79.hG (by decide) (by decide) Hd79.hU (by decide) (by decide +kernel) (fa_cons l79_0 fa_nil)
theorem R79 : Good NF (ruleR PR79 460 498 75 400) ⟨U79,125,1645,396⟩ := right_ok (B := 2) (ps := [([], 2147483615), ([5], 2145386495), ([5, 21], 2147483647)]) Hd79.hk Hd79.hG (by decide) (by decide) Hd79.hU Hd79.hu (by decide) Hd79.hy (by decide +kernel) (fa_cons r79_0 (fa_cons r79_1 (fa_cons r79_2 fa_nil)))
theorem d79 : Dead 135 75 (fun k => k = 1) p79 := dead_of (by decide) (closed_of Hd79 G79 L79 (Or.inr R79)) _ (fun k h => h) hT1
theorem Hd85 : Head 135 75 1 false p85 PR85 460 485 0 U85 75 1250 53365 1861 := head_ok h85
theorem G85 : ∀ r < 840, RingOK PR85 460 485 U85 r := rings_all (rings_cat (gapC_ok Hd85.hk Hd85.hG Hd85.hU (by decide) g85_0) (rings_cat (gapC_ok Hd85.hk Hd85.hG Hd85.hU (by decide) g85_193) (gapC_ok Hd85.hk Hd85.hG Hd85.hU (by decide) g85_434)))
theorem L85 : Good NB (ruleL PR85 460 485 75) ⟨U85,0,485-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd85.hk Hd85.hG (by decide) (by decide) Hd85.hU (by decide) (by decide +kernel) (fa_cons l85_0 fa_nil)
theorem R85 : Good NF (ruleR PR85 460 485 75 400) ⟨U85,75,1861,1250⟩ := right_ok (B := 2) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2147483647)]) Hd85.hk Hd85.hG (by decide) (by decide) Hd85.hU Hd85.hu (by decide) Hd85.hy (by decide +kernel) (fa_cons r85_0 (fa_cons r85_1 (fa_cons r85_2 fa_nil)))
theorem d85 : Dead 135 75 (fun k => k = 1) p85 := dead_of (by decide) (closed_of Hd85 G85 L85 (Or.inr R85)) _ (fun k h => h) hT1
theorem Hd91 : Head 135 75 1 false p91 PR91 460 422 0 U91 75 1520 48787 6376 := head_ok h91
theorem G91 : ∀ r < 840, RingOK PR91 460 422 U91 r := rings_all (gapC_ok Hd91.hk Hd91.hG Hd91.hU (by decide) g91_0)
theorem L91 : Good NB (ruleL PR91 460 422 75) ⟨U91,0,422-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd91.hk Hd91.hG (by decide) (by decide) Hd91.hU (by decide) (by decide +kernel) (fa_cons l91_0 fa_nil)
theorem R91 : Good NF (ruleR PR91 460 422 75 400) ⟨U91,75,6376,1520⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd91.hk Hd91.hG (by decide) (by decide) Hd91.hU Hd91.hu (by decide) Hd91.hy (by decide +kernel) (fa_cons r91_0 fa_nil)
theorem d91 : Dead 135 75 (fun k => k = 1) p91 := dead_of (by decide) (closed_of Hd91 G91 L91 (Or.inr R91)) _ (fun k h => h) hT1
theorem Hd97 : Head 135 75 1 false p97 PR97 460 454 0 U97 225 3386 54247 948 := head_ok h97
theorem G97 : ∀ r < 840, RingOK PR97 460 454 U97 r := rings_all (rings_cat (gapC_ok Hd97.hk Hd97.hG Hd97.hU (by decide) g97_0) (rings_cat (gapC_ok Hd97.hk Hd97.hG Hd97.hU (by decide) g97_86) (rings_cat (gapC_ok Hd97.hk Hd97.hG Hd97.hU (by decide) g97_240) (rings_cat (gapC_ok Hd97.hk Hd97.hG Hd97.hU (by decide) g97_314) (rings_cat (gapC_ok Hd97.hk Hd97.hG Hd97.hU (by decide) g97_477) (gapC_ok Hd97.hk Hd97.hG Hd97.hU (by decide) g97_648))))))
theorem L97 : Good NB (ruleL PR97 460 454 75) ⟨U97,0,454-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd97.hk Hd97.hG (by decide) (by decide) Hd97.hU (by decide) (by decide +kernel) (fa_cons l97_0 fa_nil)
theorem R97 : Good NF (ruleR PR97 460 454 75 400) ⟨U97,225,948,3386⟩ := right_ok (B := 4) (ps := [([], 1946157055), ([26], 1610612735), ([26, 29], 1610612735), ([26, 29, 29], 2013265919), ([26, 29, 29, 27], 2147483647), ([27], 1610612735), ([27, 29], 1610612735), ([27, 29, 29], 2013265919), ([27, 29, 29, 27], 2147483647)]) Hd97.hk Hd97.hG (by decide) (by decide) Hd97.hU Hd97.hu (by decide) Hd97.hy (by decide +kernel) (fa_cons r97_0 (fa_cons r97_1 (fa_cons r97_2 (fa_cons r97_3 (fa_cons r97_4 (fa_cons r97_5 (fa_cons r97_6 (fa_cons r97_7 (fa_cons r97_8 fa_nil)))))))))
theorem d97 : Dead 135 75 (fun k => k = 1) p97 := dead_of (by decide) (closed_of Hd97 G97 L97 (Or.inr R97)) _ (fun k h => h) hT1
theorem d103 : Dead 135 75 (fun k => k = 1) p103 := dead_of (by decide) (small_ok (by decide) (by decide) s103) _ (fun k h => h) hT1
theorem Hd109 : Head 135 75 1 false p109 PR109 460 494 0 U109 150 2652 54425 810 := head_ok h109
theorem G109 : ∀ r < 840, RingOK PR109 460 494 U109 r := rings_all (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_0) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_32) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_60) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_80) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_98) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_147) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_179) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_254) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_276) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_300) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_320) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_392) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_432) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_444) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_492) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_514) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_534) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_554) (rings_cat (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_569) (gapC_ok Hd109.hk Hd109.hG Hd109.hU (by decide) g109_794))))))))))))))))))))
theorem L109 : Good NB (ruleL PR109 460 494 75) ⟨U109,0,494-0,0⟩ := left_ok (B := 1) (ps := [([], 2130706431), ([24], 2147483647)]) Hd109.hk Hd109.hG (by decide) (by decide) Hd109.hU (by decide) (by decide +kernel) (fa_cons l109_0 (fa_cons l109_1 fa_nil))
theorem R109 : Good NF (ruleR PR109 460 494 75 400) ⟨U109,150,810,2652⟩ := right_ok (B := 12) (ps := [([], 1476395007), ([27], 1610612735), ([27, 29], 1610612735), ([27, 29, 29], 2013265919), ([27, 29, 29, 27], 1610612735), ([27, 29, 29, 27, 29], 1610612735), ([27, 29, 29, 27, 29, 29], 1610612735), ([27, 29, 29, 27, 29, 29, 29], 2013265919), ([27, 29, 29, 27, 29, 29, 29, 27], 1610612735), ([27, 29, 29, 27, 29, 29, 29, 27, 29], 1610612735), ([27, 29, 29, 27, 29, 29, 29, 27, 29, 29], 1610612735), ([27, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29], 2013265919), ([27, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27], 2147483647), ([29], 1610612735), ([29, 29], 1543503871), ([29, 29, 26], 2147483647), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 2147483647)]) Hd109.hk Hd109.hG (by decide) (by decide) Hd109.hU Hd109.hu (by decide) Hd109.hy (by decide +kernel) (fa_cons r109_0 (fa_cons r109_1 (fa_cons r109_2 (fa_cons r109_3 (fa_cons r109_4 (fa_cons r109_5 (fa_cons r109_6 (fa_cons r109_7 (fa_cons r109_8 (fa_cons r109_9 (fa_cons r109_10 (fa_cons r109_11 (fa_cons r109_12 (fa_cons r109_13 (fa_cons r109_14 (fa_cons r109_15 (fa_cons r109_16 (fa_cons r109_17 (fa_cons r109_18 fa_nil)))))))))))))))))))
theorem d109 : Dead 135 75 (fun k => k = 1) p109 := dead_of (by decide) (closed_of Hd109 G109 L109 (Or.inr R109)) _ (fun k h => h) hT1
theorem Hd115 : Head 135 75 1 false p115 PR115 460 448 0 U115 25 974 51562 2707 := head_ok h115
theorem G115 : ∀ r < 840, RingOK PR115 460 448 U115 r := rings_all (rings_cat (gapC_ok Hd115.hk Hd115.hG Hd115.hU (by decide) g115_0) (gapC_ok Hd115.hk Hd115.hG Hd115.hU (by decide) g115_798))
theorem L115 : Good NB (ruleL PR115 460 448 75) ⟨U115,0,448-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd115.hk Hd115.hG (by decide) (by decide) Hd115.hU (by decide) (by decide +kernel) (fa_cons l115_0 fa_nil)
theorem R115 : Good NF (ruleR PR115 460 448 75 400) ⟨U115,25,2707,974⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd115.hk Hd115.hG (by decide) (by decide) Hd115.hU Hd115.hu (by decide) Hd115.hy (by decide +kernel) (fa_cons r115_0 fa_nil)
theorem d115 : Dead 135 75 (fun k => k = 1) p115 := dead_of (by decide) (closed_of Hd115 G115 L115 (Or.inr R115)) _ (fun k h => h) hT1
theorem Hd121 : Head 135 75 1 false p121 PR121 460 507 0 U121 25 974 51764 2564 := head_ok h121
theorem G121 : ∀ r < 840, RingOK PR121 460 507 U121 r := rings_all (rings_cat (gapC_ok Hd121.hk Hd121.hG Hd121.hU (by decide) g121_0) (rings_cat (gapC_ok Hd121.hk Hd121.hG Hd121.hU (by decide) g121_252) (gapC_ok Hd121.hk Hd121.hG Hd121.hU (by decide) g121_512)))
theorem L121 : Good NB (ruleL PR121 460 507 75) ⟨U121,0,507-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd121.hk Hd121.hG (by decide) (by decide) Hd121.hU (by decide) (by decide +kernel) (fa_cons l121_0 fa_nil)
theorem R121 : Good NF (ruleR PR121 460 507 75 400) ⟨U121,25,2564,974⟩ := right_ok (B := 7) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29], 1610612735), ([29, 29, 29, 27, 29, 29, 29], 2147483647)]) Hd121.hk Hd121.hG (by decide) (by decide) Hd121.hU Hd121.hu (by decide) Hd121.hy (by decide +kernel) (fa_cons r121_0 (fa_cons r121_1 (fa_cons r121_2 (fa_cons r121_3 (fa_cons r121_4 (fa_cons r121_5 (fa_cons r121_6 (fa_cons r121_7 fa_nil))))))))
theorem d121 : Dead 135 75 (fun k => k = 1) p121 := dead_of (by decide) (closed_of Hd121 G121 L121 (Or.inr R121)) _ (fun k h => h) hT1
theorem d127 : Dead 135 75 (fun k => k = 1) p127 := dead_of (by decide) (small_ok (by decide) (by decide) s127) _ (fun k h => h) hT1
theorem d133 : Dead 135 75 (fun k => k = 1) p133 := dead_of (by decide) (small_ok (by decide) (by decide) s133) _ (fun k h => h) hT1
theorem d139 : Dead 135 75 (fun k => k = 1) p139 := dead_of (by decide) (small_ok (by decide) (by decide) s139) _ (fun k h => h) hT1
theorem Hd145 : Head 135 75 1 false p145 PR145 460 438 0 U145 150 4158 54114 1065 := head_ok h145
theorem G145 : ∀ r < 840, RingOK PR145 460 438 U145 r := rings_all (rings_cat (gapC_ok Hd145.hk Hd145.hG Hd145.hU (by decide) g145_0) (rings_cat (gapC_ok Hd145.hk Hd145.hG Hd145.hU (by decide) g145_60) (rings_cat (gapC_ok Hd145.hk Hd145.hG Hd145.hU (by decide) g145_120) (rings_cat (gapC_ok Hd145.hk Hd145.hG Hd145.hU (by decide) g145_154) (rings_cat (gapC_ok Hd145.hk Hd145.hG Hd145.hU (by decide) g145_264) (rings_cat (gapC_ok Hd145.hk Hd145.hG Hd145.hU (by decide) g145_326) (rings_cat (gapC_ok Hd145.hk Hd145.hG Hd145.hU (by decide) g145_413) (rings_cat (gapC_ok Hd145.hk Hd145.hG Hd145.hU (by decide) g145_493) (gapC_ok Hd145.hk Hd145.hG Hd145.hU (by decide) g145_606)))))))))
theorem L145 : Good NB (ruleL PR145 460 438 75) ⟨U145,0,438-0,0⟩ := left_ok (B := 7) (ps := [([], 1946157055), ([26], 2147481599), ([26, 11], 2147483647), ([27], 1472200687), ([27, 22], 2147483647), ([27, 4], 2147483647), ([27, 27], 1610612735), ([27, 27, 29], 1610612735), ([27, 27, 29, 29], 1610612735), ([27, 27, 29, 29, 29], 2013265919), ([27, 27, 29, 29, 29, 27], 1610612735), ([27, 27, 29, 29, 29, 27, 29], 2147483647), ([27, 29], 1610612735), ([27, 29, 29], 2013265919), ([27, 29, 29, 27], 2147483647)]) Hd145.hk Hd145.hG (by decide) (by decide) Hd145.hU (by decide) (by decide +kernel) (fa_cons l145_0 (fa_cons l145_1 (fa_cons l145_2 (fa_cons l145_3 (fa_cons l145_4 (fa_cons l145_5 (fa_cons l145_6 (fa_cons l145_7 (fa_cons l145_8 (fa_cons l145_9 (fa_cons l145_10 (fa_cons l145_11 (fa_cons l145_12 (fa_cons l145_13 (fa_cons l145_14 fa_nil)))))))))))))))
theorem R145 : Good NF (ruleR PR145 460 438 75 400) ⟨U145,150,1065,4158⟩ := right_ok (B := 7) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2013265919), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29], 2080374783), ([29, 29, 27, 29, 29, 29, 26], 2147483647)]) Hd145.hk Hd145.hG (by decide) (by decide) Hd145.hU Hd145.hu (by decide) Hd145.hy (by decide +kernel) (fa_cons r145_0 (fa_cons r145_1 (fa_cons r145_2 (fa_cons r145_3 (fa_cons r145_4 (fa_cons r145_5 (fa_cons r145_6 (fa_cons r145_7 fa_nil))))))))
theorem d145 : Dead 135 75 (fun k => k = 1) p145 := dead_of (by decide) (closed_of Hd145 G145 L145 (Or.inr R145)) _ (fun k h => h) hT1
theorem d151 : Dead 135 75 (fun k => k = 1) p151 := deadC_ok (by decide) (by decide) s151 _ hT1
theorem Hd157 : Head 135 75 1 false p157 PR157 460 419 0 U157 175 4224 50692 3548 := head_ok h157
theorem G157 : ∀ r < 840, RingOK PR157 460 419 U157 r := rings_all (gapC_ok Hd157.hk Hd157.hG Hd157.hU (by decide) g157_0)
theorem L157 : Good NB (ruleL PR157 460 419 75) ⟨U157,0,419-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd157.hk Hd157.hG (by decide) (by decide) Hd157.hU (by decide) (by decide +kernel) (fa_cons l157_0 fa_nil)
theorem R157 : Good NF (ruleR PR157 460 419 75 400) ⟨U157,175,3548,4224⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd157.hk Hd157.hG (by decide) (by decide) Hd157.hU Hd157.hu (by decide) Hd157.hy (by decide +kernel) (fa_cons r157_0 fa_nil)
theorem d157 : Dead 135 75 (fun k => k = 1) p157 := dead_of (by decide) (closed_of Hd157 G157 L157 (Or.inr R157)) _ (fun k h => h) hT1
theorem Hd163 : Head 135 75 1 false p163 PR163 460 445 0 U163 25 1766 52463 1803 := head_ok h163
theorem G163 : ∀ r < 840, RingOK PR163 460 445 U163 r := rings_all (rings_cat (gapC_ok Hd163.hk Hd163.hG Hd163.hU (by decide) g163_0) (gapC_ok Hd163.hk Hd163.hG Hd163.hU (by decide) g163_377))
theorem L163 : Good NB (ruleL PR163 460 445 75) ⟨U163,0,445-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd163.hk Hd163.hG (by decide) (by decide) Hd163.hU (by decide) (by decide +kernel) (fa_cons l163_0 fa_nil)
theorem R163 : Good NF (ruleR PR163 460 445 75 400) ⟨U163,25,1803,1766⟩ := right_ok (B := 3) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2013265919), ([29, 29, 27], 2147483647)]) Hd163.hk Hd163.hG (by decide) (by decide) Hd163.hU Hd163.hu (by decide) Hd163.hy (by decide +kernel) (fa_cons r163_0 (fa_cons r163_1 (fa_cons r163_2 (fa_cons r163_3 fa_nil))))
theorem d163 : Dead 135 75 (fun k => k = 1) p163 := dead_of (by decide) (closed_of Hd163 G163 L163 (Or.inr R163)) _ (fun k h => h) hT1
theorem d169 : Dead 135 75 (fun k => k = 1) p169 := deadC_ok (by decide) (by decide) s169 _ hT1
theorem Hd175 : Head 135 75 1 false p175 PR175 460 426 0 U175 150 2556 52330 2837 := head_ok h175
theorem G175 : ∀ r < 840, RingOK PR175 460 426 U175 r := rings_all (rings_cat (gapC_ok Hd175.hk Hd175.hG Hd175.hU (by decide) g175_0) (gapC_ok Hd175.hk Hd175.hG Hd175.hU (by decide) g175_422))
theorem L175 : Good NB (ruleL PR175 460 426 75) ⟨U175,0,426-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd175.hk Hd175.hG (by decide) (by decide) Hd175.hU (by decide) (by decide +kernel) (fa_cons l175_0 fa_nil)
theorem R175 : Good NF (ruleR PR175 460 426 75 400) ⟨U175,150,2837,2556⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd175.hk Hd175.hG (by decide) (by decide) Hd175.hU Hd175.hu (by decide) Hd175.hy (by decide +kernel) (fa_cons r175_0 fa_nil)
theorem d175 : Dead 135 75 (fun k => k = 1) p175 := dead_of (by decide) (closed_of Hd175 G175 L175 (Or.inr R175)) _ (fun k h => h) hT1
theorem d181 : Dead 135 75 (fun k => k = 1) p181 := deadC_ok (by decide) (by decide) s181 _ hT1
theorem d187 : Dead 135 75 (fun k => k = 1) p187 := dead_of (by decide) (small_ok (by decide) (by decide) s187) _ (fun k h => h) hT1
theorem d193 : Dead 135 75 (fun k => k = 1) p193 := dead_of (by decide) (small_ok (by decide) (by decide) s193) _ (fun k h => h) hT1
theorem d199 : Dead 135 75 (fun k => k = 1) p199 := dead_of (by decide) (small_ok (by decide) (by decide) s199) _ (fun k h => h) hT1
theorem d205 : Dead 135 75 (fun k => 2 ≤ k) p205 := deadC_ok (by decide) (by decide) s205 _ hT2
theorem Hd211 : Head 135 75 2 true p211 PR211 460 395 0 U211 125 1584 53013 1598 := head_ok h211
theorem G211 : ∀ r < 840, RingOK PR211 460 395 U211 r := rings_all (rings_cat (gapC_ok Hd211.hk Hd211.hG Hd211.hU (by decide) g211_0) (gapC_ok Hd211.hk Hd211.hG Hd211.hU (by decide) g211_410))
theorem L211 : Good NB (ruleL PR211 460 395 75) ⟨U211,0,395-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd211.hk Hd211.hG (by decide) (by decide) Hd211.hU (by decide) (by decide +kernel) (fa_cons l211_0 fa_nil)
theorem R211 : Good NF (ruleR PR211 460 395 75 400) ⟨U211,125,1598,1584⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd211.hk Hd211.hG (by decide) (by decide) Hd211.hU Hd211.hu (by decide) Hd211.hy (by decide +kernel) (fa_cons r211_0 fa_nil)
theorem d211 : Dead 135 75 (fun k => 2 ≤ k) p211 := dead_of (by decide) (closed_of Hd211 G211 L211 (Or.inr R211)) _ (fun k h => h) hT2
theorem d217 : Dead 135 75 (fun k => 2 ≤ k) p217 := dead_of (by decide) (small_ok (by decide) (by decide) s217) _ (fun k h => h) hT2
theorem d223 : Dead 135 75 (fun k => 2 ≤ k) p223 := dead_of (by decide) (small_ok (by decide) (by decide) s223) _ (fun k h => h) hT2
theorem Hd229 : Head 135 75 2 true p229 PR229 460 384 0 U229 75 1614 53301 1748 := head_ok h229
theorem G229 : ∀ r < 840, RingOK PR229 460 384 U229 r := rings_all (rings_cat (gapC_ok Hd229.hk Hd229.hG Hd229.hU (by decide) g229_0) (gapC_ok Hd229.hk Hd229.hG Hd229.hU (by decide) g229_372))
theorem L229 : Good NB (ruleL PR229 460 384 75) ⟨U229,0,384-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd229.hk Hd229.hG (by decide) (by decide) Hd229.hU (by decide) (by decide +kernel) (fa_cons l229_0 fa_nil)
theorem R229 : Good NF (ruleR PR229 460 384 75 400) ⟨U229,75,1748,1614⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd229.hk Hd229.hG (by decide) (by decide) Hd229.hU Hd229.hu (by decide) Hd229.hy (by decide +kernel) (fa_cons r229_0 fa_nil)
theorem d229 : Dead 135 75 (fun k => 2 ≤ k) p229 := dead_of (by decide) (closed_of Hd229 G229 L229 (Or.inr R229)) _ (fun k h => h) hT2
theorem d235 : Dead 135 75 (fun k => 2 ≤ k) p235 := dead_of (by decide) (small_ok (by decide) (by decide) s235) _ (fun k h => h) hT2
theorem d241 : Dead 135 75 (fun k => 2 ≤ k) p241 := dead_of (by decide) (small_ok (by decide) (by decide) s241) _ (fun k h => h) hT2
theorem Hd247 : Head 135 75 2 true p247 PR247 460 379 0 U247 175 3672 52887 1232 := head_ok h247
theorem G247 : ∀ r < 840, RingOK PR247 460 379 U247 r := rings_all (rings_cat (gapC_ok Hd247.hk Hd247.hG Hd247.hU (by decide) g247_0) (rings_cat (gapC_ok Hd247.hk Hd247.hG Hd247.hU (by decide) g247_144) (rings_cat (gapC_ok Hd247.hk Hd247.hG Hd247.hU (by decide) g247_271) (rings_cat (gapC_ok Hd247.hk Hd247.hG Hd247.hU (by decide) g247_410) (rings_cat (gapC_ok Hd247.hk Hd247.hG Hd247.hU (by decide) g247_554) (gapC_ok Hd247.hk Hd247.hG Hd247.hU (by decide) g247_806))))))
theorem L247 : Good NB (ruleL PR247 460 379 75) ⟨U247,0,379-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd247.hk Hd247.hG (by decide) (by decide) Hd247.hU (by decide) (by decide +kernel) (fa_cons l247_0 fa_nil)
theorem R247 : Good NF (ruleR PR247 460 379 75 400) ⟨U247,175,1232,3672⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd247.hk Hd247.hG (by decide) (by decide) Hd247.hU Hd247.hu (by decide) Hd247.hy (by decide +kernel) (fa_cons r247_0 fa_nil)
theorem d247 : Dead 135 75 (fun k => 2 ≤ k) p247 := dead_of (by decide) (closed_of Hd247 G247 L247 (Or.inr R247)) _ (fun k h => h) hT2
theorem Hd253 : Head 135 75 2 true p253 PR253 460 403 0 U253 75 134 53391 1696 := head_ok h253
theorem G253 : ∀ r < 840, RingOK PR253 460 403 U253 r := rings_all (rings_cat (gapC_ok Hd253.hk Hd253.hG Hd253.hU (by decide) g253_0) (rings_cat (gapC_ok Hd253.hk Hd253.hG Hd253.hU (by decide) g253_297) (gapC_ok Hd253.hk Hd253.hG Hd253.hU (by decide) g253_494)))
theorem L253 : Good NB (ruleL PR253 460 403 75) ⟨U253,0,403-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd253.hk Hd253.hG (by decide) (by decide) Hd253.hU (by decide) (by decide +kernel) (fa_cons l253_0 fa_nil)
theorem R253 : Good NF (ruleR PR253 460 403 75 400) ⟨U253,75,1696,134⟩ := right_ok (B := 3) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2147483647)]) Hd253.hk Hd253.hG (by decide) (by decide) Hd253.hU Hd253.hu (by decide) Hd253.hy (by decide +kernel) (fa_cons r253_0 (fa_cons r253_1 (fa_cons r253_2 (fa_cons r253_3 fa_nil))))
theorem d253 : Dead 135 75 (fun k => 2 ≤ k) p253 := dead_of (by decide) (closed_of Hd253 G253 L253 (Or.inr R253)) _ (fun k h => h) hT2
theorem d259 : Dead 135 75 (fun k => 2 ≤ k) p259 := dead_of (by decide) (small_ok (by decide) (by decide) s259) _ (fun k h => h) hT2
theorem Hd265 : Head 135 75 2 true p265 PR265 460 372 0 U265 75 974 52973 2052 := head_ok h265
theorem G265 : ∀ r < 840, RingOK PR265 460 372 U265 r := rings_all (gapC_ok Hd265.hk Hd265.hG Hd265.hU (by decide) g265_0)
theorem L265 : Good NB (ruleL PR265 460 372 75) ⟨U265,0,372-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd265.hk Hd265.hG (by decide) (by decide) Hd265.hU (by decide) (by decide +kernel) (fa_cons l265_0 fa_nil)
theorem R265 : Good NF (ruleR PR265 460 372 75 400) ⟨U265,75,2052,974⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd265.hk Hd265.hG (by decide) (by decide) Hd265.hU Hd265.hu (by decide) Hd265.hy (by decide +kernel) (fa_cons r265_0 fa_nil)
theorem d265 : Dead 135 75 (fun k => 2 ≤ k) p265 := dead_of (by decide) (closed_of Hd265 G265 L265 (Or.inr R265)) _ (fun k h => h) hT2
theorem d271 : Dead 135 75 (fun k => 2 ≤ k) p271 := dead_of (by decide) (small_ok (by decide) (by decide) s271) _ (fun k h => h) hT2
theorem d277 : Dead 135 75 (fun k => 2 ≤ k) p277 := dead_of (by decide) (small_ok (by decide) (by decide) s277) _ (fun k h => h) hT2
theorem Hd283 : Head 135 75 2 true p283 PR283 460 387 0 U283 75 1638 53673 1382 := head_ok h283
theorem G283 : ∀ r < 840, RingOK PR283 460 387 U283 r := rings_all (rings_cat (gapC_ok Hd283.hk Hd283.hG Hd283.hU (by decide) g283_0) (rings_cat (gapC_ok Hd283.hk Hd283.hG Hd283.hU (by decide) g283_324) (gapC_ok Hd283.hk Hd283.hG Hd283.hU (by decide) g283_832)))
theorem L283 : Good NB (ruleL PR283 460 387 75) ⟨U283,0,387-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd283.hk Hd283.hG (by decide) (by decide) Hd283.hU (by decide) (by decide +kernel) (fa_cons l283_0 fa_nil)
theorem R283 : Good NF (ruleR PR283 460 387 75 400) ⟨U283,75,1382,1638⟩ := right_ok (B := 3) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2013265919), ([29, 29, 27], 2147483647)]) Hd283.hk Hd283.hG (by decide) (by decide) Hd283.hU Hd283.hu (by decide) Hd283.hy (by decide +kernel) (fa_cons r283_0 (fa_cons r283_1 (fa_cons r283_2 (fa_cons r283_3 fa_nil))))
theorem d283 : Dead 135 75 (fun k => 2 ≤ k) p283 := dead_of (by decide) (closed_of Hd283 G283 L283 (Or.inr R283)) _ (fun k h => h) hT2
theorem Hd289 : Head 135 75 2 true p289 PR289 460 389 0 U289 200 3984 53823 776 := head_ok h289
theorem G289 : ∀ r < 840, RingOK PR289 460 389 U289 r := rings_all (rings_cat (gapC_ok Hd289.hk Hd289.hG Hd289.hU (by decide) g289_0) (rings_cat (gapC_ok Hd289.hk Hd289.hG Hd289.hU (by decide) g289_84) (rings_cat (gapC_ok Hd289.hk Hd289.hG Hd289.hU (by decide) g289_204) (rings_cat (gapC_ok Hd289.hk Hd289.hG Hd289.hU (by decide) g289_299) (rings_cat (gapC_ok Hd289.hk Hd289.hG Hd289.hU (by decide) g289_398) (rings_cat (gapC_ok Hd289.hk Hd289.hG Hd289.hU (by decide) g289_494) (gapC_ok Hd289.hk Hd289.hG Hd289.hU (by decide) g289_658)))))))
theorem L289 : Good NB (ruleL PR289 460 389 75) ⟨U289,0,389-0,0⟩ := left_ok (B := 1) (ps := [([], 2013265919), ([27], 2147483647)]) Hd289.hk Hd289.hG (by decide) (by decide) Hd289.hU (by decide) (by decide +kernel) (fa_cons l289_0 (fa_cons l289_1 fa_nil))
theorem R289 : Good NF (ruleR PR289 460 389 75 400) ⟨U289,200,776,3984⟩ := right_ok (B := 3) (ps := [([], 1610612735), ([29], 2013265919), ([29, 27], 1610612735), ([29, 27, 29], 2147483647)]) Hd289.hk Hd289.hG (by decide) (by decide) Hd289.hU Hd289.hu (by decide) Hd289.hy (by decide +kernel) (fa_cons r289_0 (fa_cons r289_1 (fa_cons r289_2 (fa_cons r289_3 fa_nil))))
theorem d289 : Dead 135 75 (fun k => 2 ≤ k) p289 := dead_of (by decide) (closed_of Hd289 G289 L289 (Or.inr R289)) _ (fun k h => h) hT2
theorem Hd295 : Head 135 75 2 true p295 PR295 460 442 0 U295 300 1200 54491 674 := head_ok h295
theorem G295 : ∀ r < 840, RingOK PR295 460 442 U295 r := rings_all (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_0) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_14) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_54) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_78) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_113) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_134) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_174) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_238) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_264) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_294) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_318) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_343) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_390) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_414) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_438) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_492) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_518) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_540) (rings_cat (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_560) (gapC_ok Hd295.hk Hd295.hG Hd295.hU (by decide) g295_674))))))))))))))))))))
theorem L295 : Good NB (ruleL PR295 460 442 75) ⟨U295,0,442-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd295.hk Hd295.hG (by decide) (by decide) Hd295.hU (by decide) (by decide +kernel) (fa_cons l295_0 fa_nil)
theorem R295 : Good NF (ruleR PR295 460 442 75 400) ⟨U295,300,674,1200⟩ := right_ok (B := 4) (ps := [([], 1946157055), ([26], 1610612735), ([26, 29], 1610612735), ([26, 29, 29], 2147483647), ([27], 1476395007), ([27, 27], 2147483647), ([27, 29], 1610612735), ([27, 29, 29], 1543503871), ([27, 29, 29, 29], 2147483647), ([27, 29, 29, 26], 2147483647)]) Hd295.hk Hd295.hG (by decide) (by decide) Hd295.hU Hd295.hu (by decide) Hd295.hy (by decide +kernel) (fa_cons r295_0 (fa_cons r295_1 (fa_cons r295_2 (fa_cons r295_3 (fa_cons r295_4 (fa_cons r295_5 (fa_cons r295_6 (fa_cons r295_7 (fa_cons r295_8 (fa_cons r295_9 fa_nil))))))))))
theorem d295 : Dead 135 75 (fun k => 2 ≤ k) p295 := dead_of (by decide) (closed_of Hd295 G295 L295 (Or.inr R295)) _ (fun k h => h) hT2
theorem d301 : Dead 135 75 (fun k => 2 ≤ k) p301 := deadC_ok (by decide) (by decide) s301 _ hT2
theorem Hd307 : Head 135 75 2 true p307 PR307 460 389 0 U307 125 156 52712 1887 := head_ok h307
theorem G307 : ∀ r < 840, RingOK PR307 460 389 U307 r := rings_all (rings_cat (gapC_ok Hd307.hk Hd307.hG Hd307.hU (by decide) g307_0) (gapC_ok Hd307.hk Hd307.hG Hd307.hU (by decide) g307_528))
theorem L307 : Good NB (ruleL PR307 460 389 75) ⟨U307,0,389-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd307.hk Hd307.hG (by decide) (by decide) Hd307.hU (by decide) (by decide +kernel) (fa_cons l307_0 fa_nil)
theorem R307 : Good NF (ruleR PR307 460 389 75 400) ⟨U307,125,1887,156⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd307.hk Hd307.hG (by decide) (by decide) Hd307.hU Hd307.hu (by decide) Hd307.hy (by decide +kernel) (fa_cons r307_0 fa_nil)
theorem d307 : Dead 135 75 (fun k => 2 ≤ k) p307 := dead_of (by decide) (closed_of Hd307 G307 L307 (Or.inr R307)) _ (fun k h => h) hT2
theorem Hd313 : Head 135 75 2 true p313 PR313 460 409 0 U313 300 1922 54337 762 := head_ok h313
theorem G313 : ∀ r < 840, RingOK PR313 460 409 U313 r := rings_all (rings_cat (gapC_ok Hd313.hk Hd313.hG Hd313.hU (by decide) g313_0) (rings_cat (gapC_ok Hd313.hk Hd313.hG Hd313.hU (by decide) g313_120) (rings_cat (gapC_ok Hd313.hk Hd313.hG Hd313.hU (by decide) g313_170) (rings_cat (gapC_ok Hd313.hk Hd313.hG Hd313.hU (by decide) g313_234) (rings_cat (gapC_ok Hd313.hk Hd313.hG Hd313.hU (by decide) g313_276) (rings_cat (gapC_ok Hd313.hk Hd313.hG Hd313.hU (by decide) g313_324) (rings_cat (gapC_ok Hd313.hk Hd313.hG Hd313.hU (by decide) g313_374) (rings_cat (gapC_ok Hd313.hk Hd313.hG Hd313.hU (by decide) g313_424) (rings_cat (gapC_ok Hd313.hk Hd313.hG Hd313.hU (by decide) g313_492) (rings_cat (gapC_ok Hd313.hk Hd313.hG Hd313.hU (by decide) g313_536) (gapC_ok Hd313.hk Hd313.hG Hd313.hU (by decide) g313_631)))))))))))
theorem L313 : Good NB (ruleL PR313 460 409 75) ⟨U313,0,409-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd313.hk Hd313.hG (by decide) (by decide) Hd313.hU (by decide) (by decide +kernel) (fa_cons l313_0 fa_nil)
theorem R313 : Good NF (ruleR PR313 460 409 75 400) ⟨U313,300,762,1922⟩ := right_ok (B := 2) (ps := [([], 2013265919), ([27], 1610612735), ([27, 29], 2147483647)]) Hd313.hk Hd313.hG (by decide) (by decide) Hd313.hU Hd313.hu (by decide) Hd313.hy (by decide +kernel) (fa_cons r313_0 (fa_cons r313_1 (fa_cons r313_2 fa_nil)))
theorem d313 : Dead 135 75 (fun k => 2 ≤ k) p313 := dead_of (by decide) (closed_of Hd313 G313 L313 (Or.inr R313)) _ (fun k h => h) hT2
theorem Hd319 : Head 135 75 2 true p319 PR319 460 375 0 U319 150 420 52971 2060 := head_ok h319
theorem G319 : ∀ r < 840, RingOK PR319 460 375 U319 r := rings_all (rings_cat (gapC_ok Hd319.hk Hd319.hG Hd319.hU (by decide) g319_0) (gapC_ok Hd319.hk Hd319.hG Hd319.hU (by decide) g319_438))
theorem L319 : Good NB (ruleL PR319 460 375 75) ⟨U319,0,375-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd319.hk Hd319.hG (by decide) (by decide) Hd319.hU (by decide) (by decide +kernel) (fa_cons l319_0 fa_nil)
theorem R319 : Good NF (ruleR PR319 460 375 75 400) ⟨U319,150,2060,420⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd319.hk Hd319.hG (by decide) (by decide) Hd319.hU Hd319.hu (by decide) Hd319.hy (by decide +kernel) (fa_cons r319_0 fa_nil)
theorem d319 : Dead 135 75 (fun k => 2 ≤ k) p319 := dead_of (by decide) (closed_of Hd319 G319 L319 (Or.inr R319)) _ (fun k h => h) hT2
end N7
