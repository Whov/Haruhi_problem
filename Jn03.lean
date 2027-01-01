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
theorem d3 : Dead 135 75 (fun k => k = 1) p3 := deadC_ok (by decide) (by decide) s3 _ hT1
theorem d9 : Dead 135 75 (fun k => k = 1) p9 := dead_of (by decide) (small_ok (by decide) (by decide) s9) _ (fun k h => h) hT1
theorem d15 : Dead 135 75 (fun k => k = 1) p15 := deadC_ok (by decide) (by decide) s15 _ hT1
theorem Hd21 : Head 135 75 1 false p21 PR21 460 478 0 U21 75 4116 53080 2139 := head_ok h21
theorem G21 : ∀ r < 840, RingOK PR21 460 478 U21 r := rings_all (rings_cat (gapC_ok Hd21.hk Hd21.hG Hd21.hU (by decide) g21_0) (rings_cat (gapC_ok Hd21.hk Hd21.hG Hd21.hU (by decide) g21_368) (gapC_ok Hd21.hk Hd21.hG Hd21.hU (by decide) g21_768)))
theorem L21 : Good NB (ruleL PR21 460 478 75) ⟨U21,0,478-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd21.hk Hd21.hG (by decide) (by decide) Hd21.hU (by decide) (by decide +kernel) (fa_cons l21_0 fa_nil)
theorem R21 : Good NF (ruleR PR21 460 478 75 400) ⟨U21,75,2139,4116⟩ := right_ok (B := 6) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2013265919), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29], 2147483647)]) Hd21.hk Hd21.hG (by decide) (by decide) Hd21.hU Hd21.hu (by decide) Hd21.hy (by decide +kernel) (fa_cons r21_0 (fa_cons r21_1 (fa_cons r21_2 (fa_cons r21_3 (fa_cons r21_4 (fa_cons r21_5 (fa_cons r21_6 fa_nil)))))))
theorem d21 : Dead 135 75 (fun k => k = 1) p21 := dead_of (by decide) (closed_of Hd21 G21 L21 (Or.inr R21)) _ (fun k h => h) hT1
theorem Hd27 : Head 135 75 1 false p27 PR27 460 432 0 U27 200 1116 51999 1334 := head_ok h27
theorem G27 : ∀ r < 840, RingOK PR27 460 432 U27 r := rings_all (rings_cat (gapC_ok Hd27.hk Hd27.hG Hd27.hU (by decide) g27_0) (rings_cat (gapC_ok Hd27.hk Hd27.hG Hd27.hU (by decide) g27_302) (gapC_ok Hd27.hk Hd27.hG Hd27.hU (by decide) g27_778)))
theorem L27 : Good NB (ruleL PR27 460 432 75) ⟨U27,0,432-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd27.hk Hd27.hG (by decide) (by decide) Hd27.hU (by decide) (by decide +kernel) (fa_cons l27_0 fa_nil)
theorem R27 : Good NF (ruleR PR27 460 432 75 400) ⟨U27,200,1334,1116⟩ := right_ok (B := 4) (ps := [([], 2013265919), ([27], 1610612735), ([27, 29], 1610612735), ([27, 29, 29], 1610612735), ([27, 29, 29, 29], 2147483647)]) Hd27.hk Hd27.hG (by decide) (by decide) Hd27.hU Hd27.hu (by decide) Hd27.hy (by decide +kernel) (fa_cons r27_0 (fa_cons r27_1 (fa_cons r27_2 (fa_cons r27_3 (fa_cons r27_4 fa_nil)))))
theorem d27 : Dead 135 75 (fun k => k = 1) p27 := dead_of (by decide) (closed_of Hd27 G27 L27 (Or.inr R27)) _ (fun k h => h) hT1
theorem Hd33 : Head 135 75 1 false p33 PR33 460 495 0 U33 75 4116 53096 2140 := head_ok h33
theorem G33 : ∀ r < 840, RingOK PR33 460 495 U33 r := rings_all (rings_cat (gapC_ok Hd33.hk Hd33.hG Hd33.hU (by decide) g33_0) (rings_cat (gapC_ok Hd33.hk Hd33.hG Hd33.hU (by decide) g33_257) (gapC_ok Hd33.hk Hd33.hG Hd33.hU (by decide) g33_486)))
theorem L33 : Good NB (ruleL PR33 460 495 75) ⟨U33,0,495-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd33.hk Hd33.hG (by decide) (by decide) Hd33.hU (by decide) (by decide +kernel) (fa_cons l33_0 fa_nil)
theorem R33 : Good NF (ruleR PR33 460 495 75 400) ⟨U33,75,2140,4116⟩ := right_ok (B := 6) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2013265919), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29], 2147483647)]) Hd33.hk Hd33.hG (by decide) (by decide) Hd33.hU Hd33.hu (by decide) Hd33.hy (by decide +kernel) (fa_cons r33_0 (fa_cons r33_1 (fa_cons r33_2 (fa_cons r33_3 (fa_cons r33_4 (fa_cons r33_5 (fa_cons r33_6 fa_nil)))))))
theorem d33 : Dead 135 75 (fun k => k = 1) p33 := dead_of (by decide) (closed_of Hd33 G33 L33 (Or.inr R33)) _ (fun k h => h) hT1
theorem Hd39 : Head 135 75 1 false p39 PR39 460 444 0 U39 75 4154 50539 3266 := head_ok h39
theorem G39 : ∀ r < 840, RingOK PR39 460 444 U39 r := rings_all (gapC_ok Hd39.hk Hd39.hG Hd39.hU (by decide) g39_0)
theorem L39 : Good NB (ruleL PR39 460 444 75) ⟨U39,0,444-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd39.hk Hd39.hG (by decide) (by decide) Hd39.hU (by decide) (by decide +kernel) (fa_cons l39_0 fa_nil)
theorem R39 : Good NF (ruleR PR39 460 444 75 400) ⟨U39,75,3266,4154⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd39.hk Hd39.hG (by decide) (by decide) Hd39.hU Hd39.hu (by decide) Hd39.hy (by decide +kernel) (fa_cons r39_0 fa_nil)
theorem d39 : Dead 135 75 (fun k => k = 1) p39 := dead_of (by decide) (closed_of Hd39 G39 L39 (Or.inr R39)) _ (fun k h => h) hT1
theorem d45 : Dead 135 75 (fun k => k = 1) p45 := deadC_ok (by decide) (by decide) s45 _ hT1
theorem d51 : Dead 135 75 (fun k => k = 1) p51 := deadC_ok (by decide) (by decide) s51 _ hT1
theorem d57 : Dead 135 75 (fun k => k = 1) p57 := deadC_ok (by decide) (by decide) s57 _ hT1
theorem d63 : Dead 135 75 (fun k => k = 1) p63 := dead_of (by decide) (small_ok (by decide) (by decide) s63) _ (fun k h => h) hT1
theorem d69 : Dead 135 75 (fun k => k = 1) p69 := deadC_ok (by decide) (by decide) s69 _ hT1
theorem d75 : Dead 135 75 (fun k => k = 1) p75 := deadC_ok (by decide) (by decide) s75 _ hT1
theorem Hd81 : Head 135 75 1 false p81 PR81 460 436 0 U81 150 438 52215 1582 := head_ok h81
theorem G81 : ∀ r < 840, RingOK PR81 460 436 U81 r := rings_all (rings_cat (gapC_ok Hd81.hk Hd81.hG Hd81.hU (by decide) g81_0) (gapC_ok Hd81.hk Hd81.hG Hd81.hU (by decide) g81_428))
theorem L81 : Good NB (ruleL PR81 460 436 75) ⟨U81,0,436-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd81.hk Hd81.hG (by decide) (by decide) Hd81.hU (by decide) (by decide +kernel) (fa_cons l81_0 fa_nil)
theorem R81 : Good NF (ruleR PR81 460 436 75 400) ⟨U81,150,1582,438⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd81.hk Hd81.hG (by decide) (by decide) Hd81.hU Hd81.hu (by decide) Hd81.hy (by decide +kernel) (fa_cons r81_0 fa_nil)
theorem d81 : Dead 135 75 (fun k => k = 1) p81 := dead_of (by decide) (closed_of Hd81 G81 L81 (Or.inr R81)) _ (fun k h => h) hT1
theorem Hd87 : Head 135 75 1 false p87 PR87 460 457 0 U87 25 3632 52136 2142 := head_ok h87
theorem G87 : ∀ r < 840, RingOK PR87 460 457 U87 r := rings_all (rings_cat (gapC_ok Hd87.hk Hd87.hG Hd87.hU (by decide) g87_0) (rings_cat (gapC_ok Hd87.hk Hd87.hG Hd87.hU (by decide) g87_384) (gapC_ok Hd87.hk Hd87.hG Hd87.hU (by decide) g87_693)))
theorem L87 : Good NB (ruleL PR87 460 457 75) ⟨U87,0,457-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd87.hk Hd87.hG (by decide) (by decide) Hd87.hU (by decide) (by decide +kernel) (fa_cons l87_0 fa_nil)
theorem R87 : Good NF (ruleR PR87 460 457 75 400) ⟨U87,25,2142,3632⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd87.hk Hd87.hG (by decide) (by decide) Hd87.hU Hd87.hu (by decide) Hd87.hy (by decide +kernel) (fa_cons r87_0 fa_nil)
theorem d87 : Dead 135 75 (fun k => k = 1) p87 := dead_of (by decide) (closed_of Hd87 G87 L87 (Or.inr R87)) _ (fun k h => h) hT1
theorem Hd93 : Head 135 75 1 false p93 PR93 460 444 0 U93 225 1994 53721 1464 := head_ok h93
theorem G93 : ∀ r < 840, RingOK PR93 460 444 U93 r := rings_all (rings_cat (gapC_ok Hd93.hk Hd93.hG Hd93.hU (by decide) g93_0) (rings_cat (gapC_ok Hd93.hk Hd93.hG Hd93.hU (by decide) g93_204) (rings_cat (gapC_ok Hd93.hk Hd93.hG Hd93.hU (by decide) g93_434) (gapC_ok Hd93.hk Hd93.hG Hd93.hU (by decide) g93_674))))
theorem L93 : Good NB (ruleL PR93 460 444 75) ⟨U93,0,444-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd93.hk Hd93.hG (by decide) (by decide) Hd93.hU (by decide) (by decide +kernel) (fa_cons l93_0 fa_nil)
theorem R93 : Good NF (ruleR PR93 460 444 75 400) ⟨U93,225,1464,1994⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd93.hk Hd93.hG (by decide) (by decide) Hd93.hU Hd93.hu (by decide) Hd93.hy (by decide +kernel) (fa_cons r93_0 fa_nil)
theorem d93 : Dead 135 75 (fun k => k = 1) p93 := dead_of (by decide) (closed_of Hd93 G93 L93 (Or.inr R93)) _ (fun k h => h) hT1
theorem Hd99 : Head 135 75 1 false p99 PR99 460 473 0 U99 125 86 53268 1486 := head_ok h99
theorem G99 : ∀ r < 840, RingOK PR99 460 473 U99 r := rings_all (rings_cat (gapC_ok Hd99.hk Hd99.hG Hd99.hU (by decide) g99_0) (rings_cat (gapC_ok Hd99.hk Hd99.hG Hd99.hU (by decide) g99_180) (rings_cat (gapC_ok Hd99.hk Hd99.hG Hd99.hU (by decide) g99_396) (gapC_ok Hd99.hk Hd99.hG Hd99.hU (by decide) g99_512))))
theorem L99 : Good NB (ruleL PR99 460 473 75) ⟨U99,0,473-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd99.hk Hd99.hG (by decide) (by decide) Hd99.hU (by decide) (by decide +kernel) (fa_cons l99_0 fa_nil)
theorem R99 : Good NF (ruleR PR99 460 473 75 400) ⟨U99,125,1486,86⟩ := right_ok (B := 9) (ps := [([], 1610612735), ([29], 1476395007), ([29, 27], 1610612735), ([29, 27, 29], 1610612735), ([29, 27, 29, 29], 1610612735), ([29, 27, 29, 29, 29], 2013265919), ([29, 27, 29, 29, 29, 27], 1610612735), ([29, 27, 29, 29, 29, 27, 29], 1610612735), ([29, 27, 29, 29, 29, 27, 29, 29], 1610612735), ([29, 27, 29, 29, 29, 27, 29, 29, 29], 2147483647), ([29, 29], 2013265919), ([29, 29, 27], 2147483647)]) Hd99.hk Hd99.hG (by decide) (by decide) Hd99.hU Hd99.hu (by decide) Hd99.hy (by decide +kernel) (fa_cons r99_0 (fa_cons r99_1 (fa_cons r99_2 (fa_cons r99_3 (fa_cons r99_4 (fa_cons r99_5 (fa_cons r99_6 (fa_cons r99_7 (fa_cons r99_8 (fa_cons r99_9 (fa_cons r99_10 (fa_cons r99_11 fa_nil))))))))))))
theorem d99 : Dead 135 75 (fun k => k = 1) p99 := dead_of (by decide) (closed_of Hd99 G99 L99 (Or.inr R99)) _ (fun k h => h) hT1
theorem d105 : Dead 135 75 (fun k => k = 1) p105 := dead_of (by decide) (small_ok (by decide) (by decide) s105) _ (fun k h => h) hT1
theorem Hd111 : Head 135 75 1 false p111 PR111 460 435 0 U111 75 974 53212 1964 := head_ok h111
theorem G111 : ∀ r < 840, RingOK PR111 460 435 U111 r := rings_all (rings_cat (gapC_ok Hd111.hk Hd111.hG Hd111.hU (by decide) g111_0) (gapC_ok Hd111.hk Hd111.hG Hd111.hU (by decide) g111_544))
theorem L111 : Good NB (ruleL PR111 460 435 75) ⟨U111,0,435-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd111.hk Hd111.hG (by decide) (by decide) Hd111.hU (by decide) (by decide +kernel) (fa_cons l111_0 fa_nil)
theorem R111 : Good NF (ruleR PR111 460 435 75 400) ⟨U111,75,1964,974⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd111.hk Hd111.hG (by decide) (by decide) Hd111.hU Hd111.hu (by decide) Hd111.hy (by decide +kernel) (fa_cons r111_0 fa_nil)
theorem d111 : Dead 135 75 (fun k => k = 1) p111 := dead_of (by decide) (closed_of Hd111 G111 L111 (Or.inr R111)) _ (fun k h => h) hT1
theorem d117 : Dead 135 75 (fun k => k = 1) p117 := dead_of (by decide) (small_ok (by decide) (by decide) s117) _ (fun k h => h) hT1
theorem d123 : Dead 135 75 (fun k => k = 1) p123 := dead_of (by decide) (small_ok (by decide) (by decide) s123) _ (fun k h => h) hT1
theorem Hd129 : Head 135 75 1 false p129 PR129 460 453 0 U129 75 1638 53874 1320 := head_ok h129
theorem G129 : ∀ r < 840, RingOK PR129 460 453 U129 r := rings_all (rings_cat (gapC_ok Hd129.hk Hd129.hG Hd129.hU (by decide) g129_0) (rings_cat (gapC_ok Hd129.hk Hd129.hG Hd129.hU (by decide) g129_128) (rings_cat (gapC_ok Hd129.hk Hd129.hG Hd129.hU (by decide) g129_288) (rings_cat (gapC_ok Hd129.hk Hd129.hG Hd129.hU (by decide) g129_422) (gapC_ok Hd129.hk Hd129.hG Hd129.hU (by decide) g129_575)))))
theorem L129 : Good NB (ruleL PR129 460 453 75) ⟨U129,0,453-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd129.hk Hd129.hG (by decide) (by decide) Hd129.hU (by decide) (by decide +kernel) (fa_cons l129_0 fa_nil)
theorem R129 : Good NF (ruleR PR129 460 453 75 400) ⟨U129,75,1320,1638⟩ := right_ok (B := 11) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1476395007), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29], 2013265919), ([29, 29, 29, 27, 29, 29, 27], 2147483647), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 27, 29, 29, 29, 27], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27], 2147483647)]) Hd129.hk Hd129.hG (by decide) (by decide) Hd129.hU Hd129.hu (by decide) Hd129.hy (by decide +kernel) (fa_cons r129_0 (fa_cons r129_1 (fa_cons r129_2 (fa_cons r129_3 (fa_cons r129_4 (fa_cons r129_5 (fa_cons r129_6 (fa_cons r129_7 (fa_cons r129_8 (fa_cons r129_9 (fa_cons r129_10 (fa_cons r129_11 (fa_cons r129_12 (fa_cons r129_13 (fa_cons r129_14 (fa_cons r129_15 (fa_cons r129_16 fa_nil)))))))))))))))))
theorem d129 : Dead 135 75 (fun k => k = 1) p129 := dead_of (by decide) (closed_of Hd129 G129 L129 (Or.inr R129)) _ (fun k h => h) hT1
theorem d135 : Dead 135 75 (fun k => k = 1) p135 := dead_of (by decide) (small_ok (by decide) (by decide) s135) _ (fun k h => h) hT1
theorem d141 : Dead 135 75 (fun k => k = 1) p141 := dead_of (by decide) (small_ok (by decide) (by decide) s141) _ (fun k h => h) hT1
theorem Hd147 : Head 135 75 1 false p147 PR147 460 476 0 U147 75 4010 51508 2329 := head_ok h147
theorem G147 : ∀ r < 840, RingOK PR147 460 476 U147 r := rings_all (rings_cat (gapC_ok Hd147.hk Hd147.hG Hd147.hU (by decide) g147_0) (gapC_ok Hd147.hk Hd147.hG Hd147.hU (by decide) g147_412))
theorem L147 : Good NB (ruleL PR147 460 476 75) ⟨U147,0,476-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd147.hk Hd147.hG (by decide) (by decide) Hd147.hU (by decide) (by decide +kernel) (fa_cons l147_0 fa_nil)
theorem R147 : Good NF (ruleR PR147 460 476 75 400) ⟨U147,75,2329,4010⟩ := right_ok (B := 8) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29], 1610612735), ([29, 29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 29, 27, 29, 29, 29, 27], 2147483647)]) Hd147.hk Hd147.hG (by decide) (by decide) Hd147.hU Hd147.hu (by decide) Hd147.hy (by decide +kernel) (fa_cons r147_0 (fa_cons r147_1 (fa_cons r147_2 (fa_cons r147_3 (fa_cons r147_4 (fa_cons r147_5 (fa_cons r147_6 (fa_cons r147_7 (fa_cons r147_8 fa_nil)))))))))
theorem d147 : Dead 135 75 (fun k => k = 1) p147 := dead_of (by decide) (closed_of Hd147 G147 L147 (Or.inr R147)) _ (fun k h => h) hT1
theorem d153 : Dead 135 75 (fun k => k = 1) p153 := deadC_ok (by decide) (by decide) s153 _ hT1
theorem d159 : Dead 135 75 (fun k => k = 1) p159 := deadC_ok (by decide) (by decide) s159 _ hT1
theorem d165 : Dead 135 75 (fun k => k = 1) p165 := deadC_ok (by decide) (by decide) s165 _ hT1
theorem d171 : Dead 135 75 (fun k => k = 1) p171 := deadC_ok (by decide) (by decide) s171 _ hT1
theorem Hd177 : Head 135 75 1 false p177 PR177 460 560 0 U177 150 3410 52132 1789 := head_ok h177
theorem G177 : ∀ r < 840, RingOK PR177 460 560 U177 r := rings_all (rings_cat (gapC_ok Hd177.hk Hd177.hG Hd177.hU (by decide) g177_0) (rings_cat (gapC_ok Hd177.hk Hd177.hG Hd177.hU (by decide) g177_30) (rings_cat (gapC_ok Hd177.hk Hd177.hG Hd177.hU (by decide) g177_48) (rings_cat (gapC_ok Hd177.hk Hd177.hG Hd177.hU (by decide) g177_60) (rings_cat (gapC_ok Hd177.hk Hd177.hG Hd177.hU (by decide) g177_86) (rings_cat (gapC_ok Hd177.hk Hd177.hG Hd177.hU (by decide) g177_128) (rings_cat (gapC_ok Hd177.hk Hd177.hG Hd177.hU (by decide) g177_134) (rings_cat (gapC_ok Hd177.hk Hd177.hG Hd177.hU (by decide) g177_198) (rings_cat (gapC_ok Hd177.hk Hd177.hG Hd177.hU (by decide) g177_318) (rings_cat (gapC_ok Hd177.hk Hd177.hG Hd177.hU (by decide) g177_430) (gapC_ok Hd177.hk Hd177.hG Hd177.hU (by decide) g177_528)))))))))))
theorem L177 : Good NB (ruleL PR177 460 560 75) ⟨U177,0,560-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd177.hk Hd177.hG (by decide) (by decide) Hd177.hU (by decide) (by decide +kernel) (fa_cons l177_0 fa_nil)
theorem R177 : Good NF (ruleR PR177 460 560 75 400) ⟨U177,150,1789,3410⟩ := right_ok (B := 12) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1476395007), ([29, 29, 29], 1946157055), ([29, 29, 29, 27], 2147483647), ([29, 29, 29, 26], 1602224127), ([29, 29, 29, 26, 23], 2147483647), ([29, 29, 29, 26, 29], 1610612735), ([29, 29, 29, 26, 29, 29], 1610612735), ([29, 29, 29, 26, 29, 29, 29], 2147483647), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1543503871), ([29, 29, 27, 29, 29, 26], 2147483647), ([29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 27, 29, 29, 29, 27], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29, 29], 1476395007), ([29, 29, 27, 29, 29, 29, 27, 29, 29, 27], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 29], 2147483647), ([29, 29, 27, 29, 29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 29], 2147483647)]) Hd177.hk Hd177.hG (by decide) (by decide) Hd177.hU Hd177.hu (by decide) Hd177.hy (by decide +kernel) (fa_cons r177_0 (fa_cons r177_1 (fa_cons r177_2 (fa_cons r177_3 (fa_cons r177_4 (fa_cons r177_5 (fa_cons r177_6 (fa_cons r177_7 (fa_cons r177_8 (fa_cons r177_9 (fa_cons r177_10 (fa_cons r177_11 (fa_cons r177_12 (fa_cons r177_13 (fa_cons r177_14 (fa_cons r177_15 (fa_cons r177_16 (fa_cons r177_17 (fa_cons r177_18 (fa_cons r177_19 (fa_cons r177_20 (fa_cons r177_21 (fa_cons r177_22 fa_nil)))))))))))))))))))))))
theorem d177 : Dead 135 75 (fun k => k = 1) p177 := dead_of (by decide) (closed_of Hd177 G177 L177 (Or.inr R177)) _ (fun k h => h) hT1
theorem Hd183 : Head 135 75 1 false p183 PR183 460 445 0 U183 150 302 52894 2292 := head_ok h183
theorem G183 : ∀ r < 840, RingOK PR183 460 445 U183 r := rings_all (rings_cat (gapC_ok Hd183.hk Hd183.hG Hd183.hU (by decide) g183_0) (rings_cat (gapC_ok Hd183.hk Hd183.hG Hd183.hU (by decide) g183_320) (gapC_ok Hd183.hk Hd183.hG Hd183.hU (by decide) g183_588)))
theorem L183 : Good NB (ruleL PR183 460 445 75) ⟨U183,0,445-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd183.hk Hd183.hG (by decide) (by decide) Hd183.hU (by decide) (by decide +kernel) (fa_cons l183_0 fa_nil)
theorem R183 : Good NF (ruleR PR183 460 445 75 400) ⟨U183,150,2292,302⟩ := right_ok (B := 5) (ps := [([], 1610612735), ([29], 2013265919), ([29, 27], 1610612735), ([29, 27, 29], 1610612735), ([29, 27, 29, 29], 1610612735), ([29, 27, 29, 29, 29], 2147483647)]) Hd183.hk Hd183.hG (by decide) (by decide) Hd183.hU Hd183.hu (by decide) Hd183.hy (by decide +kernel) (fa_cons r183_0 (fa_cons r183_1 (fa_cons r183_2 (fa_cons r183_3 (fa_cons r183_4 (fa_cons r183_5 fa_nil))))))
theorem d183 : Dead 135 75 (fun k => k = 1) p183 := dead_of (by decide) (closed_of Hd183 G183 L183 (Or.inr R183)) _ (fun k h => h) hT1
theorem d189 : Dead 135 75 (fun k => k = 1) p189 := dead_of (by decide) (small_ok (by decide) (by decide) s189) _ (fun k h => h) hT1
theorem Hd195 : Head 135 75 1 false p195 PR195 460 440 0 U195 200 3192 51716 3005 := head_ok h195
theorem G195 : ∀ r < 840, RingOK PR195 460 440 U195 r := rings_all (rings_cat (gapC_ok Hd195.hk Hd195.hG Hd195.hU (by decide) g195_0) (gapC_ok Hd195.hk Hd195.hG Hd195.hU (by decide) g195_666))
theorem L195 : Good NB (ruleL PR195 460 440 75) ⟨U195,0,440-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd195.hk Hd195.hG (by decide) (by decide) Hd195.hU (by decide) (by decide +kernel) (fa_cons l195_0 fa_nil)
theorem R195 : Good NF (ruleR PR195 460 440 75 400) ⟨U195,200,3005,3192⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd195.hk Hd195.hG (by decide) (by decide) Hd195.hU Hd195.hu (by decide) Hd195.hy (by decide +kernel) (fa_cons r195_0 fa_nil)
theorem d195 : Dead 135 75 (fun k => k = 1) p195 := dead_of (by decide) (closed_of Hd195 G195 L195 (Or.inr R195)) _ (fun k h => h) hT1
theorem Hd201 : Head 135 75 1 false p201 PR201 460 504 0 U201 150 420 52494 2751 := head_ok h201
theorem G201 : ∀ r < 840, RingOK PR201 460 504 U201 r := rings_all (rings_cat (gapC_ok Hd201.hk Hd201.hG Hd201.hU (by decide) g201_0) (rings_cat (gapC_ok Hd201.hk Hd201.hG Hd201.hU (by decide) g201_146) (rings_cat (gapC_ok Hd201.hk Hd201.hG Hd201.hU (by decide) g201_309) (gapC_ok Hd201.hk Hd201.hG Hd201.hU (by decide) g201_512))))
theorem L201 : Good NB (ruleL PR201 460 504 75) ⟨U201,0,504-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd201.hk Hd201.hG (by decide) (by decide) Hd201.hU (by decide) (by decide +kernel) (fa_cons l201_0 fa_nil)
theorem R201 : Good NF (ruleR PR201 460 504 75 400) ⟨U201,150,2751,420⟩ := right_ok (B := 9) (ps := [([], 2013265919), ([27], 1610612735), ([27, 29], 1610612735), ([27, 29, 29], 1610612735), ([27, 29, 29, 29], 2013265919), ([27, 29, 29, 29, 27], 1610612735), ([27, 29, 29, 29, 27, 29], 1610612735), ([27, 29, 29, 29, 27, 29, 29], 1610612735), ([27, 29, 29, 29, 27, 29, 29, 29], 2013265919), ([27, 29, 29, 29, 27, 29, 29, 29, 27], 2147483647)]) Hd201.hk Hd201.hG (by decide) (by decide) Hd201.hU Hd201.hu (by decide) Hd201.hy (by decide +kernel) (fa_cons r201_0 (fa_cons r201_1 (fa_cons r201_2 (fa_cons r201_3 (fa_cons r201_4 (fa_cons r201_5 (fa_cons r201_6 (fa_cons r201_7 (fa_cons r201_8 (fa_cons r201_9 fa_nil))))))))))
theorem d201 : Dead 135 75 (fun k => k = 1) p201 := dead_of (by decide) (closed_of Hd201 G201 L201 (Or.inr R201)) _ (fun k h => h) hT1
theorem Hd207 : Head 135 75 2 true p207 PR207 460 388 0 U207 125 3254 52707 1890 := head_ok h207
theorem G207 : ∀ r < 840, RingOK PR207 460 388 U207 r := rings_all (rings_cat (gapC_ok Hd207.hk Hd207.hG Hd207.hU (by decide) g207_0) (gapC_ok Hd207.hk Hd207.hG Hd207.hU (by decide) g207_409))
theorem L207 : Good NB (ruleL PR207 460 388 75) ⟨U207,0,388-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd207.hk Hd207.hG (by decide) (by decide) Hd207.hU (by decide) (by decide +kernel) (fa_cons l207_0 fa_nil)
theorem R207 : Good NF (ruleR PR207 460 388 75 400) ⟨U207,125,1890,3254⟩ := right_ok (B := 3) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2147483647)]) Hd207.hk Hd207.hG (by decide) (by decide) Hd207.hU Hd207.hu (by decide) Hd207.hy (by decide +kernel) (fa_cons r207_0 (fa_cons r207_1 (fa_cons r207_2 (fa_cons r207_3 fa_nil))))
theorem d207 : Dead 135 75 (fun k => 2 ≤ k) p207 := dead_of (by decide) (closed_of Hd207 G207 L207 (Or.inr R207)) _ (fun k h => h) hT2
theorem Hd213 : Head 135 75 2 true p213 PR213 460 392 0 U213 250 1490 52899 1246 := head_ok h213
theorem G213 : ∀ r < 840, RingOK PR213 460 392 U213 r := rings_all (rings_cat (gapC_ok Hd213.hk Hd213.hG Hd213.hU (by decide) g213_0) (rings_cat (gapC_ok Hd213.hk Hd213.hG Hd213.hU (by decide) g213_254) (rings_cat (gapC_ok Hd213.hk Hd213.hG Hd213.hU (by decide) g213_478) (gapC_ok Hd213.hk Hd213.hG Hd213.hU (by decide) g213_804))))
theorem L213 : Good NB (ruleL PR213 460 392 75) ⟨U213,0,392-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd213.hk Hd213.hG (by decide) (by decide) Hd213.hU (by decide) (by decide +kernel) (fa_cons l213_0 fa_nil)
theorem R213 : Good NF (ruleR PR213 460 392 75 400) ⟨U213,250,1246,1490⟩ := right_ok (B := 2) (ps := [([], 2080374783), ([26], 1610612735), ([26, 29], 2147483647)]) Hd213.hk Hd213.hG (by decide) (by decide) Hd213.hU Hd213.hu (by decide) Hd213.hy (by decide +kernel) (fa_cons r213_0 (fa_cons r213_1 (fa_cons r213_2 fa_nil)))
theorem d213 : Dead 135 75 (fun k => 2 ≤ k) p213 := dead_of (by decide) (closed_of Hd213 G213 L213 (Or.inr R213)) _ (fun k h => h) hT2
theorem Hd219 : Head 135 75 2 true p219 PR219 460 345 0 U219 75 1614 51913 3058 := head_ok h219
theorem G219 : ∀ r < 840, RingOK PR219 460 345 U219 r := rings_all (gapC_ok Hd219.hk Hd219.hG Hd219.hU (by decide) g219_0)
theorem L219 : Good NB (ruleL PR219 460 345 75) ⟨U219,0,345-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd219.hk Hd219.hG (by decide) (by decide) Hd219.hU (by decide) (by decide +kernel) (fa_cons l219_0 fa_nil)
theorem R219 : Good NF (ruleR PR219 460 345 75 400) ⟨U219,75,3058,1614⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd219.hk Hd219.hG (by decide) (by decide) Hd219.hU Hd219.hu (by decide) Hd219.hy (by decide +kernel) (fa_cons r219_0 fa_nil)
theorem d219 : Dead 135 75 (fun k => 2 ≤ k) p219 := dead_of (by decide) (closed_of Hd219 G219 L219 (Or.inr R219)) _ (fun k h => h) hT2
theorem Hd225 : Head 135 75 2 true p225 PR225 460 354 0 U225 200 294 52696 1833 := head_ok h225
theorem G225 : ∀ r < 840, RingOK PR225 460 354 U225 r := rings_all (rings_cat (gapC_ok Hd225.hk Hd225.hG Hd225.hU (by decide) g225_0) (gapC_ok Hd225.hk Hd225.hG Hd225.hU (by decide) g225_396))
theorem L225 : Good NB (ruleL PR225 460 354 75) ⟨U225,0,354-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd225.hk Hd225.hG (by decide) (by decide) Hd225.hU (by decide) (by decide +kernel) (fa_cons l225_0 fa_nil)
theorem R225 : Good NF (ruleR PR225 460 354 75 400) ⟨U225,200,1833,294⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd225.hk Hd225.hG (by decide) (by decide) Hd225.hU Hd225.hu (by decide) Hd225.hy (by decide +kernel) (fa_cons r225_0 fa_nil)
theorem d225 : Dead 135 75 (fun k => 2 ≤ k) p225 := dead_of (by decide) (closed_of Hd225 G225 L225 (Or.inr R225)) _ (fun k h => h) hT2
theorem Hd231 : Head 135 75 2 true p231 PR231 460 381 0 U231 75 3084 50381 4662 := head_ok h231
theorem G231 : ∀ r < 840, RingOK PR231 460 381 U231 r := rings_all (gapC_ok Hd231.hk Hd231.hG Hd231.hU (by decide) g231_0)
theorem L231 : Good NB (ruleL PR231 460 381 75) ⟨U231,0,381-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd231.hk Hd231.hG (by decide) (by decide) Hd231.hU (by decide) (by decide +kernel) (fa_cons l231_0 fa_nil)
theorem R231 : Good NF (ruleR PR231 460 381 75 400) ⟨U231,75,4662,3084⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd231.hk Hd231.hG (by decide) (by decide) Hd231.hU Hd231.hu (by decide) Hd231.hy (by decide +kernel) (fa_cons r231_0 fa_nil)
theorem d231 : Dead 135 75 (fun k => 2 ≤ k) p231 := dead_of (by decide) (closed_of Hd231 G231 L231 (Or.inr R231)) _ (fun k h => h) hT2
theorem Hd237 : Head 135 75 2 true p237 PR237 460 412 0 U237 150 3974 54403 702 := head_ok h237
theorem G237 : ∀ r < 840, RingOK PR237 460 412 U237 r := rings_all (rings_cat (gapC_ok Hd237.hk Hd237.hG Hd237.hU (by decide) g237_0) (rings_cat (gapC_ok Hd237.hk Hd237.hG Hd237.hU (by decide) g237_74) (rings_cat (gapC_ok Hd237.hk Hd237.hG Hd237.hU (by decide) g237_144) (rings_cat (gapC_ok Hd237.hk Hd237.hG Hd237.hU (by decide) g237_152) (rings_cat (gapC_ok Hd237.hk Hd237.hG Hd237.hU (by decide) g237_169) (rings_cat (gapC_ok Hd237.hk Hd237.hG Hd237.hU (by decide) g237_240) (rings_cat (gapC_ok Hd237.hk Hd237.hG Hd237.hU (by decide) g237_276) (rings_cat (gapC_ok Hd237.hk Hd237.hG Hd237.hU (by decide) g237_302) (rings_cat (gapC_ok Hd237.hk Hd237.hG Hd237.hU (by decide) g237_366) (rings_cat (gapC_ok Hd237.hk Hd237.hG Hd237.hU (by decide) g237_410) (rings_cat (gapC_ok Hd237.hk Hd237.hG Hd237.hU (by decide) g237_440) (rings_cat (gapC_ok Hd237.hk Hd237.hG Hd237.hU (by decide) g237_504) (rings_cat (gapC_ok Hd237.hk Hd237.hG Hd237.hU (by decide) g237_536) (rings_cat (gapC_ok Hd237.hk Hd237.hG Hd237.hU (by decide) g237_602) (rings_cat (gapC_ok Hd237.hk Hd237.hG Hd237.hU (by decide) g237_674) (gapC_ok Hd237.hk Hd237.hG Hd237.hU (by decide) g237_838))))))))))))))))
theorem L237 : Good NB (ruleL PR237 460 412 75) ⟨U237,0,412-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd237.hk Hd237.hG (by decide) (by decide) Hd237.hU (by decide) (by decide +kernel) (fa_cons l237_0 fa_nil)
theorem R237 : Good NF (ruleR PR237 460 412 75 400) ⟨U237,150,702,3974⟩ := right_ok (B := 5) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 2147483647)]) Hd237.hk Hd237.hG (by decide) (by decide) Hd237.hU Hd237.hu (by decide) Hd237.hy (by decide +kernel) (fa_cons r237_0 (fa_cons r237_1 (fa_cons r237_2 (fa_cons r237_3 (fa_cons r237_4 (fa_cons r237_5 fa_nil))))))
theorem d237 : Dead 135 75 (fun k => 2 ≤ k) p237 := dead_of (by decide) (closed_of Hd237 G237 L237 (Or.inr R237)) _ (fun k h => h) hT2
theorem d243 : Dead 135 75 (fun k => 2 ≤ k) p243 := dead_of (by decide) (small_ok (by decide) (by decide) s243) _ (fun k h => h) hT2
theorem Hd249 : Head 135 75 2 true p249 PR249 460 370 0 U249 50 1970 52511 2050 := head_ok h249
theorem G249 : ∀ r < 840, RingOK PR249 460 370 U249 r := rings_all (rings_cat (gapC_ok Hd249.hk Hd249.hG Hd249.hU (by decide) g249_0) (gapC_ok Hd249.hk Hd249.hG Hd249.hU (by decide) g249_423))
theorem L249 : Good NB (ruleL PR249 460 370 75) ⟨U249,0,370-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd249.hk Hd249.hG (by decide) (by decide) Hd249.hU (by decide) (by decide +kernel) (fa_cons l249_0 fa_nil)
theorem R249 : Good NF (ruleR PR249 460 370 75 400) ⟨U249,50,2050,1970⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd249.hk Hd249.hG (by decide) (by decide) Hd249.hU Hd249.hu (by decide) Hd249.hy (by decide +kernel) (fa_cons r249_0 fa_nil)
theorem d249 : Dead 135 75 (fun k => 2 ≤ k) p249 := dead_of (by decide) (closed_of Hd249 G249 L249 (Or.inr R249)) _ (fun k h => h) hT2
theorem d255 : Dead 135 75 (fun k => 2 ≤ k) p255 := dead_of (by decide) (small_ok (by decide) (by decide) s255) _ (fun k h => h) hT2
theorem d261 : Dead 135 75 (fun k => 2 ≤ k) p261 := deadC_ok (by decide) (by decide) s261 _ hT2
theorem d267 : Dead 135 75 (fun k => 2 ≤ k) p267 := dead_of (by decide) (small_ok (by decide) (by decide) s267) _ (fun k h => h) hT2
theorem Hd273 : Head 135 75 2 true p273 PR273 460 397 0 U273 75 1718 53976 1099 := head_ok h273
theorem G273 : ∀ r < 840, RingOK PR273 460 397 U273 r := rings_all (rings_cat (gapC_ok Hd273.hk Hd273.hG Hd273.hU (by decide) g273_0) (rings_cat (gapC_ok Hd273.hk Hd273.hG Hd273.hU (by decide) g273_128) (rings_cat (gapC_ok Hd273.hk Hd273.hG Hd273.hU (by decide) g273_288) (rings_cat (gapC_ok Hd273.hk Hd273.hG Hd273.hU (by decide) g273_410) (rings_cat (gapC_ok Hd273.hk Hd273.hG Hd273.hU (by decide) g273_504) (gapC_ok Hd273.hk Hd273.hG Hd273.hU (by decide) g273_586))))))
theorem L273 : Good NB (ruleL PR273 460 397 75) ⟨U273,0,397-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd273.hk Hd273.hG (by decide) (by decide) Hd273.hU (by decide) (by decide +kernel) (fa_cons l273_0 fa_nil)
theorem R273 : Good NF (ruleR PR273 460 397 75 400) ⟨U273,75,1099,1718⟩ := right_ok (B := 8) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1476395007), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 27, 29, 29, 29, 27], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29], 2147483647), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29], 1610612735), ([29, 29, 29, 27, 29, 29, 29], 2147483647)]) Hd273.hk Hd273.hG (by decide) (by decide) Hd273.hU Hd273.hu (by decide) Hd273.hy (by decide +kernel) (fa_cons r273_0 (fa_cons r273_1 (fa_cons r273_2 (fa_cons r273_3 (fa_cons r273_4 (fa_cons r273_5 (fa_cons r273_6 (fa_cons r273_7 (fa_cons r273_8 (fa_cons r273_9 (fa_cons r273_10 (fa_cons r273_11 (fa_cons r273_12 (fa_cons r273_13 fa_nil))))))))))))))
theorem d273 : Dead 135 75 (fun k => 2 ≤ k) p273 := dead_of (by decide) (closed_of Hd273 G273 L273 (Or.inr R273)) _ (fun k h => h) hT2
theorem Hd279 : Head 135 75 2 true p279 PR279 460 393 0 U279 200 1608 53723 884 := head_ok h279
theorem G279 : ∀ r < 840, RingOK PR279 460 393 U279 r := rings_all (rings_cat (gapC_ok Hd279.hk Hd279.hG Hd279.hU (by decide) g279_0) (rings_cat (gapC_ok Hd279.hk Hd279.hG Hd279.hU (by decide) g279_128) (rings_cat (gapC_ok Hd279.hk Hd279.hG Hd279.hU (by decide) g279_290) (rings_cat (gapC_ok Hd279.hk Hd279.hG Hd279.hU (by decide) g279_428) (rings_cat (gapC_ok Hd279.hk Hd279.hG Hd279.hU (by decide) g279_510) (gapC_ok Hd279.hk Hd279.hG Hd279.hU (by decide) g279_626))))))
theorem L279 : Good NB (ruleL PR279 460 393 75) ⟨U279,0,393-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd279.hk Hd279.hG (by decide) (by decide) Hd279.hU (by decide) (by decide +kernel) (fa_cons l279_0 fa_nil)
theorem R279 : Good NF (ruleR PR279 460 393 75 400) ⟨U279,200,884,1608⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd279.hk Hd279.hG (by decide) (by decide) Hd279.hU Hd279.hu (by decide) Hd279.hy (by decide +kernel) (fa_cons r279_0 fa_nil)
theorem d279 : Dead 135 75 (fun k => 2 ≤ k) p279 := dead_of (by decide) (closed_of Hd279 G279 L279 (Or.inr R279)) _ (fun k h => h) hT2
theorem Hd285 : Head 135 75 2 true p285 PR285 460 369 0 U285 75 174 52838 2181 := head_ok h285
theorem G285 : ∀ r < 840, RingOK PR285 460 369 U285 r := rings_all (rings_cat (gapC_ok Hd285.hk Hd285.hG Hd285.hU (by decide) g285_0) (gapC_ok Hd285.hk Hd285.hG Hd285.hU (by decide) g285_560))
theorem L285 : Good NB (ruleL PR285 460 369 75) ⟨U285,0,369-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd285.hk Hd285.hG (by decide) (by decide) Hd285.hU (by decide) (by decide +kernel) (fa_cons l285_0 fa_nil)
theorem R285 : Good NF (ruleR PR285 460 369 75 400) ⟨U285,75,2181,174⟩ := right_ok (B := 4) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2080374783), ([29, 29, 29, 26], 2147483647)]) Hd285.hk Hd285.hG (by decide) (by decide) Hd285.hU Hd285.hu (by decide) Hd285.hy (by decide +kernel) (fa_cons r285_0 (fa_cons r285_1 (fa_cons r285_2 (fa_cons r285_3 (fa_cons r285_4 fa_nil)))))
theorem d285 : Dead 135 75 (fun k => 2 ≤ k) p285 := dead_of (by decide) (closed_of Hd285 G285 L285 (Or.inr R285)) _ (fun k h => h) hT2
theorem d291 : Dead 135 75 (fun k => 2 ≤ k) p291 := deadC_ok (by decide) (by decide) s291 _ hT2
theorem Hd297 : Head 135 75 2 true p297 PR297 460 390 0 U297 75 1736 53621 1440 := head_ok h297
theorem G297 : ∀ r < 840, RingOK PR297 460 390 U297 r := rings_all (rings_cat (gapC_ok Hd297.hk Hd297.hG Hd297.hU (by decide) g297_0) (rings_cat (gapC_ok Hd297.hk Hd297.hG Hd297.hU (by decide) g297_204) (rings_cat (gapC_ok Hd297.hk Hd297.hG Hd297.hU (by decide) g297_486) (gapC_ok Hd297.hk Hd297.hG Hd297.hU (by decide) g297_828))))
theorem L297 : Good NB (ruleL PR297 460 390 75) ⟨U297,0,390-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd297.hk Hd297.hG (by decide) (by decide) Hd297.hU (by decide) (by decide +kernel) (fa_cons l297_0 fa_nil)
theorem R297 : Good NF (ruleR PR297 460 390 75 400) ⟨U297,75,1440,1736⟩ := right_ok (B := 6) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2013265919), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29], 2147483647)]) Hd297.hk Hd297.hG (by decide) (by decide) Hd297.hU Hd297.hu (by decide) Hd297.hy (by decide +kernel) (fa_cons r297_0 (fa_cons r297_1 (fa_cons r297_2 (fa_cons r297_3 (fa_cons r297_4 (fa_cons r297_5 (fa_cons r297_6 fa_nil)))))))
theorem d297 : Dead 135 75 (fun k => 2 ≤ k) p297 := dead_of (by decide) (closed_of Hd297 G297 L297 (Or.inr R297)) _ (fun k h => h) hT2
theorem Hd303 : Head 135 75 2 true p303 PR303 460 398 0 U303 150 302 53215 1862 := head_ok h303
theorem G303 : ∀ r < 840, RingOK PR303 460 398 U303 r := rings_all (rings_cat (gapC_ok Hd303.hk Hd303.hG Hd303.hU (by decide) g303_0) (rings_cat (gapC_ok Hd303.hk Hd303.hG Hd303.hU (by decide) g303_312) (gapC_ok Hd303.hk Hd303.hG Hd303.hU (by decide) g303_558)))
theorem L303 : Good NB (ruleL PR303 460 398 75) ⟨U303,0,398-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd303.hk Hd303.hG (by decide) (by decide) Hd303.hU (by decide) (by decide +kernel) (fa_cons l303_0 fa_nil)
theorem R303 : Good NF (ruleR PR303 460 398 75 400) ⟨U303,150,1862,302⟩ := right_ok (B := 5) (ps := [([], 1610612735), ([29], 2013265919), ([29, 27], 1610612735), ([29, 27, 29], 1610612735), ([29, 27, 29, 29], 1610612735), ([29, 27, 29, 29, 29], 2147483647)]) Hd303.hk Hd303.hG (by decide) (by decide) Hd303.hU Hd303.hu (by decide) Hd303.hy (by decide +kernel) (fa_cons r303_0 (fa_cons r303_1 (fa_cons r303_2 (fa_cons r303_3 (fa_cons r303_4 (fa_cons r303_5 fa_nil))))))
theorem d303 : Dead 135 75 (fun k => 2 ≤ k) p303 := dead_of (by decide) (closed_of Hd303 G303 L303 (Or.inr R303)) _ (fun k h => h) hT2
theorem d309 : Dead 135 75 (fun k => 2 ≤ k) p309 := dead_of (by decide) (small_ok (by decide) (by decide) s309) _ (fun k h => h) hT2
theorem d315 : Dead 135 75 (fun k => 2 ≤ k) p315 := dead_of (by decide) (small_ok (by decide) (by decide) s315) _ (fun k h => h) hT2
end N7
