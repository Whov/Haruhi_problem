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
theorem Hd5 : Head 135 75 1 false p5 PR5 460 441 0 U5 125 3254 52928 1794 := head_ok h5
theorem G5 : ∀ r < 840, RingOK PR5 460 441 U5 r := rings_all (rings_cat (gapC_ok Hd5.hk Hd5.hG Hd5.hU (by decide) g5_0) (rings_cat (gapC_ok Hd5.hk Hd5.hG Hd5.hU (by decide) g5_289) (gapC_ok Hd5.hk Hd5.hG Hd5.hU (by decide) g5_612)))
theorem L5 : Good NB (ruleL PR5 460 441 75) ⟨U5,0,441-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd5.hk Hd5.hG (by decide) (by decide) Hd5.hU (by decide) (by decide +kernel) (fa_cons l5_0 fa_nil)
theorem R5 : Good NF (ruleR PR5 460 441 75 400) ⟨U5,125,1794,3254⟩ := right_ok (B := 7) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29], 2013265919), ([29, 29, 29, 27, 29, 29, 27], 2147483647)]) Hd5.hk Hd5.hG (by decide) (by decide) Hd5.hU Hd5.hu (by decide) Hd5.hy (by decide +kernel) (fa_cons r5_0 (fa_cons r5_1 (fa_cons r5_2 (fa_cons r5_3 (fa_cons r5_4 (fa_cons r5_5 (fa_cons r5_6 (fa_cons r5_7 fa_nil))))))))
theorem d5 : Dead 135 75 (fun k => k = 1) p5 := dead_of (by decide) (closed_of Hd5 G5 L5 (Or.inr R5)) _ (fun k h => h) hT1
theorem Hd11 : Head 135 75 1 false p11 PR11 460 453 0 U11 75 1638 53874 1320 := head_ok h11
theorem G11 : ∀ r < 840, RingOK PR11 460 453 U11 r := rings_all (rings_cat (gapC_ok Hd11.hk Hd11.hG Hd11.hU (by decide) g11_0) (rings_cat (gapC_ok Hd11.hk Hd11.hG Hd11.hU (by decide) g11_128) (rings_cat (gapC_ok Hd11.hk Hd11.hG Hd11.hU (by decide) g11_288) (rings_cat (gapC_ok Hd11.hk Hd11.hG Hd11.hU (by decide) g11_422) (gapC_ok Hd11.hk Hd11.hG Hd11.hU (by decide) g11_575)))))
theorem L11 : Good NB (ruleL PR11 460 453 75) ⟨U11,0,453-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd11.hk Hd11.hG (by decide) (by decide) Hd11.hU (by decide) (by decide +kernel) (fa_cons l11_0 fa_nil)
theorem R11 : Good NF (ruleR PR11 460 453 75 400) ⟨U11,75,1320,1638⟩ := right_ok (B := 11) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1476395007), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29], 2013265919), ([29, 29, 29, 27, 29, 29, 27], 2147483647), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 27, 29, 29, 29, 27], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27], 2147483647)]) Hd11.hk Hd11.hG (by decide) (by decide) Hd11.hU Hd11.hu (by decide) Hd11.hy (by decide +kernel) (fa_cons r11_0 (fa_cons r11_1 (fa_cons r11_2 (fa_cons r11_3 (fa_cons r11_4 (fa_cons r11_5 (fa_cons r11_6 (fa_cons r11_7 (fa_cons r11_8 (fa_cons r11_9 (fa_cons r11_10 (fa_cons r11_11 (fa_cons r11_12 (fa_cons r11_13 (fa_cons r11_14 (fa_cons r11_15 (fa_cons r11_16 fa_nil)))))))))))))))))
theorem d11 : Dead 135 75 (fun k => k = 1) p11 := dead_of (by decide) (closed_of Hd11 G11 L11 (Or.inr R11)) _ (fun k h => h) hT1
theorem d17 : Dead 135 75 (fun k => k = 1) p17 := dead_of (by decide) (small_ok (by decide) (by decide) s17) _ (fun k h => h) hT1
theorem Hd23 : Head 135 75 1 false p23 PR23 460 470 0 U23 175 4688 52237 2054 := head_ok h23
theorem G23 : ∀ r < 840, RingOK PR23 460 470 U23 r := rings_all (rings_cat (gapC_ok Hd23.hk Hd23.hG Hd23.hU (by decide) g23_0) (gapC_ok Hd23.hk Hd23.hG Hd23.hU (by decide) g23_456))
theorem L23 : Good NB (ruleL PR23 460 470 75) ⟨U23,0,470-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd23.hk Hd23.hG (by decide) (by decide) Hd23.hU (by decide) (by decide +kernel) (fa_cons l23_0 fa_nil)
theorem R23 : Good NF (ruleR PR23 460 470 75 400) ⟨U23,175,2054,4688⟩ := right_ok (B := 4) (ps := [([], 2013265919), ([27], 1610612735), ([27, 29], 1610612735), ([27, 29, 29], 2013265919), ([27, 29, 29, 27], 2147483647)]) Hd23.hk Hd23.hG (by decide) (by decide) Hd23.hU Hd23.hu (by decide) Hd23.hy (by decide +kernel) (fa_cons r23_0 (fa_cons r23_1 (fa_cons r23_2 (fa_cons r23_3 (fa_cons r23_4 fa_nil)))))
theorem d23 : Dead 135 75 (fun k => k = 1) p23 := dead_of (by decide) (closed_of Hd23 G23 L23 (Or.inr R23)) _ (fun k h => h) hT1
theorem Hd29 : Head 135 75 1 false p29 PR29 460 487 0 U29 125 966 53500 1268 := head_ok h29
theorem G29 : ∀ r < 840, RingOK PR29 460 487 U29 r := rings_all (rings_cat (gapC_ok Hd29.hk Hd29.hG Hd29.hU (by decide) g29_0) (rings_cat (gapC_ok Hd29.hk Hd29.hG Hd29.hU (by decide) g29_111) (rings_cat (gapC_ok Hd29.hk Hd29.hG Hd29.hU (by decide) g29_152) (rings_cat (gapC_ok Hd29.hk Hd29.hG Hd29.hU (by decide) g29_174) (rings_cat (gapC_ok Hd29.hk Hd29.hG Hd29.hU (by decide) g29_252) (rings_cat (gapC_ok Hd29.hk Hd29.hG Hd29.hU (by decide) g29_300) (rings_cat (gapC_ok Hd29.hk Hd29.hG Hd29.hU (by decide) g29_320) (rings_cat (gapC_ok Hd29.hk Hd29.hG Hd29.hU (by decide) g29_366) (rings_cat (gapC_ok Hd29.hk Hd29.hG Hd29.hU (by decide) g29_420) (rings_cat (gapC_ok Hd29.hk Hd29.hG Hd29.hU (by decide) g29_477) (rings_cat (gapC_ok Hd29.hk Hd29.hG Hd29.hU (by decide) g29_540) (gapC_ok Hd29.hk Hd29.hG Hd29.hU (by decide) g29_626))))))))))))
theorem L29 : Good NB (ruleL PR29 460 487 75) ⟨U29,0,487-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd29.hk Hd29.hG (by decide) (by decide) Hd29.hU (by decide) (by decide +kernel) (fa_cons l29_0 fa_nil)
theorem R29 : Good NF (ruleR PR29 460 487 75 400) ⟨U29,125,1268,966⟩ := right_ok (B := 11) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 1946157055), ([29, 29, 29, 26], 1610612735), ([29, 29, 29, 26, 29], 1610612735), ([29, 29, 29, 26, 29, 29], 1476395007), ([29, 29, 29, 26, 29, 29, 27], 1610612735), ([29, 29, 29, 26, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 26, 29, 29, 27, 29, 29], 1610612735), ([29, 29, 29, 26, 29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 29, 26, 29, 29, 27, 29, 29, 29, 27], 2147483647), ([29, 29, 29, 26, 29, 29, 29], 2080374783), ([29, 29, 29, 26, 29, 29, 29, 26], 1610612735), ([29, 29, 29, 26, 29, 29, 29, 26, 29], 1610612735), ([29, 29, 29, 26, 29, 29, 29, 26, 29, 29], 2013265919), ([29, 29, 29, 26, 29, 29, 29, 26, 29, 29, 27], 2147483647), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29], 1946157055), ([29, 29, 29, 27, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29, 29, 27, 29], 2147483647), ([29, 29, 29, 27, 29, 29, 26], 1610612735), ([29, 29, 29, 27, 29, 29, 26, 29], 2147483647)]) Hd29.hk Hd29.hG (by decide) (by decide) Hd29.hU Hd29.hu (by decide) Hd29.hy (by decide +kernel) (fa_cons r29_0 (fa_cons r29_1 (fa_cons r29_2 (fa_cons r29_3 (fa_cons r29_4 (fa_cons r29_5 (fa_cons r29_6 (fa_cons r29_7 (fa_cons r29_8 (fa_cons r29_9 (fa_cons r29_10 (fa_cons r29_11 (fa_cons r29_12 (fa_cons r29_13 (fa_cons r29_14 (fa_cons r29_15 (fa_cons r29_16 (fa_cons r29_17 (fa_cons r29_18 (fa_cons r29_19 (fa_cons r29_20 (fa_cons r29_21 (fa_cons r29_22 (fa_cons r29_23 fa_nil))))))))))))))))))))))))
theorem d29 : Dead 135 75 (fun k => k = 1) p29 := dead_of (by decide) (closed_of Hd29 G29 L29 (Or.inr R29)) _ (fun k h => h) hT1
theorem Hd35 : Head 135 75 1 false p35 PR35 460 422 0 U35 75 1520 48787 6376 := head_ok h35
theorem G35 : ∀ r < 840, RingOK PR35 460 422 U35 r := rings_all (gapC_ok Hd35.hk Hd35.hG Hd35.hU (by decide) g35_0)
theorem L35 : Good NB (ruleL PR35 460 422 75) ⟨U35,0,422-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd35.hk Hd35.hG (by decide) (by decide) Hd35.hU (by decide) (by decide +kernel) (fa_cons l35_0 fa_nil)
theorem R35 : Good NF (ruleR PR35 460 422 75 400) ⟨U35,75,6376,1520⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd35.hk Hd35.hG (by decide) (by decide) Hd35.hU Hd35.hu (by decide) Hd35.hy (by decide +kernel) (fa_cons r35_0 fa_nil)
theorem d35 : Dead 135 75 (fun k => k = 1) p35 := dead_of (by decide) (closed_of Hd35 G35 L35 (Or.inr R35)) _ (fun k h => h) hT1
theorem Hd41 : Head 135 75 1 false p41 PR41 460 608 0 U41 150 4016 48778 3811 := head_ok h41
theorem G41 : ∀ r < 840, RingOK PR41 460 608 U41 r := rings_all (gapC_ok Hd41.hk Hd41.hG Hd41.hU (by decide) g41_0)
theorem L41 : Good NB (ruleL PR41 460 608 75) ⟨U41,0,608-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd41.hk Hd41.hG (by decide) (by decide) Hd41.hU (by decide) (by decide +kernel) (fa_cons l41_0 fa_nil)
theorem R41 : Good NF (ruleR PR41 460 608 75 400) ⟨U41,150,3811,4016⟩ := right_ok (B := 1) (ps := [([], 2013265919), ([27], 2147483647)]) Hd41.hk Hd41.hG (by decide) (by decide) Hd41.hU Hd41.hu (by decide) Hd41.hy (by decide +kernel) (fa_cons r41_0 (fa_cons r41_1 fa_nil))
theorem d41 : Dead 135 75 (fun k => k = 1) p41 := dead_of (by decide) (closed_of Hd41 G41 L41 (Or.inr R41)) _ (fun k h => h) hT1
theorem Hd47 : Head 135 75 1 false p47 PR47 460 429 0 U47 150 2934 50745 3045 := head_ok h47
theorem G47 : ∀ r < 840, RingOK PR47 460 429 U47 r := rings_all (gapC_ok Hd47.hk Hd47.hG Hd47.hU (by decide) g47_0)
theorem L47 : Good NB (ruleL PR47 460 429 75) ⟨U47,0,429-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd47.hk Hd47.hG (by decide) (by decide) Hd47.hU (by decide) (by decide +kernel) (fa_cons l47_0 fa_nil)
theorem R47 : Good NF (ruleR PR47 460 429 75 400) ⟨U47,150,3045,2934⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd47.hk Hd47.hG (by decide) (by decide) Hd47.hU Hd47.hu (by decide) Hd47.hy (by decide +kernel) (fa_cons r47_0 fa_nil)
theorem d47 : Dead 135 75 (fun k => k = 1) p47 := dead_of (by decide) (closed_of Hd47 G47 L47 (Or.inr R47)) _ (fun k h => h) hT1
theorem d53 : Dead 135 75 (fun k => k = 1) p53 := deadC_ok (by decide) (by decide) s53 _ hT1
theorem Hd59 : Head 135 75 1 false p59 PR59 460 471 0 U59 175 4806 53115 1177 := head_ok h59
theorem G59 : ∀ r < 840, RingOK PR59 460 471 U59 r := rings_all (rings_cat (gapC_ok Hd59.hk Hd59.hG Hd59.hU (by decide) g59_0) (rings_cat (gapC_ok Hd59.hk Hd59.hG Hd59.hU (by decide) g59_134) (rings_cat (gapC_ok Hd59.hk Hd59.hG Hd59.hU (by decide) g59_191) (rings_cat (gapC_ok Hd59.hk Hd59.hG Hd59.hU (by decide) g59_300) (rings_cat (gapC_ok Hd59.hk Hd59.hG Hd59.hU (by decide) g59_374) (rings_cat (gapC_ok Hd59.hk Hd59.hG Hd59.hU (by decide) g59_434) (gapC_ok Hd59.hk Hd59.hG Hd59.hU (by decide) g59_552)))))))
theorem L59 : Good NB (ruleL PR59 460 471 75) ⟨U59,0,471-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd59.hk Hd59.hG (by decide) (by decide) Hd59.hU (by decide) (by decide +kernel) (fa_cons l59_0 fa_nil)
theorem R59 : Good NF (ruleR PR59 460 471 75 400) ⟨U59,175,1177,4806⟩ := right_ok (B := 4) (ps := [([], 1474297855), ([27], 1610612735), ([27, 29], 1610612735), ([27, 29, 29], 2013265919), ([27, 29, 29, 27], 2147483647), ([29], 2146435071), ([29, 20], 2147483647), ([21], 1610612735), ([21, 29], 1610612735), ([21, 29, 29], 2013265919), ([21, 29, 29, 27], 2147483647)]) Hd59.hk Hd59.hG (by decide) (by decide) Hd59.hU Hd59.hu (by decide) Hd59.hy (by decide +kernel) (fa_cons r59_0 (fa_cons r59_1 (fa_cons r59_2 (fa_cons r59_3 (fa_cons r59_4 (fa_cons r59_5 (fa_cons r59_6 (fa_cons r59_7 (fa_cons r59_8 (fa_cons r59_9 (fa_cons r59_10 fa_nil)))))))))))
theorem d59 : Dead 135 75 (fun k => k = 1) p59 := dead_of (by decide) (closed_of Hd59 G59 L59 (Or.inr R59)) _ (fun k h => h) hT1
theorem d65 : Dead 135 75 (fun k => k = 1) p65 := dead_of (by decide) (small_ok (by decide) (by decide) s65) _ (fun k h => h) hT1
theorem Hd71 : Head 135 75 1 false p71 PR71 460 473 0 U71 175 4664 50413 2501 := head_ok h71
theorem G71 : ∀ r < 840, RingOK PR71 460 473 U71 r := rings_all (rings_cat (gapC_ok Hd71.hk Hd71.hG Hd71.hU (by decide) g71_0) (gapC_ok Hd71.hk Hd71.hG Hd71.hU (by decide) g71_632))
theorem L71 : Good NB (ruleL PR71 460 473 75) ⟨U71,0,473-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd71.hk Hd71.hG (by decide) (by decide) Hd71.hU (by decide) (by decide +kernel) (fa_cons l71_0 fa_nil)
theorem R71 : Good NF (ruleR PR71 460 473 75 400) ⟨U71,175,2501,4664⟩ := right_ok (B := 1) (ps := [([], 2145386495), ([21], 2147483647)]) Hd71.hk Hd71.hG (by decide) (by decide) Hd71.hU Hd71.hu (by decide) Hd71.hy (by decide +kernel) (fa_cons r71_0 (fa_cons r71_1 fa_nil))
theorem d71 : Dead 135 75 (fun k => k = 1) p71 := dead_of (by decide) (closed_of Hd71 G71 L71 (Or.inr R71)) _ (fun k h => h) hT1
theorem Hd77 : Head 135 75 1 false p77 PR77 460 496 0 U77 100 180 50920 2017 := head_ok h77
theorem G77 : ∀ r < 840, RingOK PR77 460 496 U77 r := rings_all (rings_cat (gapC_ok Hd77.hk Hd77.hG Hd77.hU (by decide) g77_0) (rings_cat (gapC_ok Hd77.hk Hd77.hG Hd77.hU (by decide) g77_218) (rings_cat (gapC_ok Hd77.hk Hd77.hG Hd77.hU (by decide) g77_494) (gapC_ok Hd77.hk Hd77.hG Hd77.hU (by decide) g77_830))))
theorem L77 : Good NB (ruleL PR77 460 496 75) ⟨U77,0,496-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd77.hk Hd77.hG (by decide) (by decide) Hd77.hU (by decide) (by decide +kernel) (fa_cons l77_0 fa_nil)
theorem R77 : Good NF (ruleR PR77 460 496 75 400) ⟨U77,100,2017,180⟩ := right_ok (B := 8) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29], 1476395007), ([29, 29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 29, 27, 29, 29, 29, 27], 2147483647), ([29, 29, 29, 27, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29, 29, 27, 29], 2147483647)]) Hd77.hk Hd77.hG (by decide) (by decide) Hd77.hU Hd77.hu (by decide) Hd77.hy (by decide +kernel) (fa_cons r77_0 (fa_cons r77_1 (fa_cons r77_2 (fa_cons r77_3 (fa_cons r77_4 (fa_cons r77_5 (fa_cons r77_6 (fa_cons r77_7 (fa_cons r77_8 (fa_cons r77_9 (fa_cons r77_10 fa_nil)))))))))))
theorem d77 : Dead 135 75 (fun k => k = 1) p77 := dead_of (by decide) (closed_of Hd77 G77 L77 (Or.inr R77)) _ (fun k h => h) hT1
theorem Hd83 : Head 135 75 1 false p83 PR83 460 448 0 U83 25 974 51328 2941 := head_ok h83
theorem G83 : ∀ r < 840, RingOK PR83 460 448 U83 r := rings_all (rings_cat (gapC_ok Hd83.hk Hd83.hG Hd83.hU (by decide) g83_0) (gapC_ok Hd83.hk Hd83.hG Hd83.hU (by decide) g83_632))
theorem L83 : Good NB (ruleL PR83 460 448 75) ⟨U83,0,448-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd83.hk Hd83.hG (by decide) (by decide) Hd83.hU (by decide) (by decide +kernel) (fa_cons l83_0 fa_nil)
theorem R83 : Good NF (ruleR PR83 460 448 75 400) ⟨U83,25,2941,974⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd83.hk Hd83.hG (by decide) (by decide) Hd83.hU Hd83.hu (by decide) Hd83.hy (by decide +kernel) (fa_cons r83_0 fa_nil)
theorem d83 : Dead 135 75 (fun k => k = 1) p83 := dead_of (by decide) (closed_of Hd83 G83 L83 (Or.inr R83)) _ (fun k h => h) hT1
theorem d89 : Dead 135 75 (fun k => k = 1) p89 := dead_of (by decide) (small_ok (by decide) (by decide) s89) _ (fun k h => h) hT1
theorem Hd95 : Head 135 75 1 false p95 PR95 460 471 0 U95 50 1970 52734 2018 := head_ok h95
theorem G95 : ∀ r < 840, RingOK PR95 460 471 U95 r := rings_all (rings_cat (gapC_ok Hd95.hk Hd95.hG Hd95.hU (by decide) g95_0) (rings_cat (gapC_ok Hd95.hk Hd95.hG Hd95.hU (by decide) g95_249) (gapC_ok Hd95.hk Hd95.hG Hd95.hU (by decide) g95_434)))
theorem L95 : Good NB (ruleL PR95 460 471 75) ⟨U95,0,471-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd95.hk Hd95.hG (by decide) (by decide) Hd95.hU (by decide) (by decide +kernel) (fa_cons l95_0 fa_nil)
theorem R95 : Good NF (ruleR PR95 460 471 75 400) ⟨U95,50,2018,1970⟩ := right_ok (B := 4) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 2147483647)]) Hd95.hk Hd95.hG (by decide) (by decide) Hd95.hU Hd95.hu (by decide) Hd95.hy (by decide +kernel) (fa_cons r95_0 (fa_cons r95_1 (fa_cons r95_2 (fa_cons r95_3 (fa_cons r95_4 fa_nil)))))
theorem d95 : Dead 135 75 (fun k => k = 1) p95 := dead_of (by decide) (closed_of Hd95 G95 L95 (Or.inr R95)) _ (fun k h => h) hT1
theorem d101 : Dead 135 75 (fun k => k = 1) p101 := dead_of (by decide) (small_ok (by decide) (by decide) s101) _ (fun k h => h) hT1
theorem d107 : Dead 135 75 (fun k => k = 1) p107 := deadC_ok (by decide) (by decide) s107 _ hT1
theorem d113 : Dead 135 75 (fun k => k = 1) p113 := dead_of (by decide) (small_ok (by decide) (by decide) s113) _ (fun k h => h) hT1
theorem Hd119 : Head 135 75 1 false p119 PR119 460 472 0 U119 125 1644 53736 1017 := head_ok h119
theorem G119 : ∀ r < 840, RingOK PR119 460 472 U119 r := rings_all (rings_cat (gapC_ok Hd119.hk Hd119.hG Hd119.hU (by decide) g119_0) (rings_cat (gapC_ok Hd119.hk Hd119.hG Hd119.hU (by decide) g119_51) (rings_cat (gapC_ok Hd119.hk Hd119.hG Hd119.hU (by decide) g119_128) (rings_cat (gapC_ok Hd119.hk Hd119.hG Hd119.hU (by decide) g119_170) (rings_cat (gapC_ok Hd119.hk Hd119.hG Hd119.hU (by decide) g119_270) (rings_cat (gapC_ok Hd119.hk Hd119.hG Hd119.hU (by decide) g119_320) (rings_cat (gapC_ok Hd119.hk Hd119.hG Hd119.hU (by decide) g119_396) (rings_cat (gapC_ok Hd119.hk Hd119.hG Hd119.hU (by decide) g119_445) (rings_cat (gapC_ok Hd119.hk Hd119.hG Hd119.hU (by decide) g119_526) (rings_cat (gapC_ok Hd119.hk Hd119.hG Hd119.hU (by decide) g119_554) (gapC_ok Hd119.hk Hd119.hG Hd119.hU (by decide) g119_607)))))))))))
theorem L119 : Good NB (ruleL PR119 460 472 75) ⟨U119,0,472-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd119.hk Hd119.hG (by decide) (by decide) Hd119.hU (by decide) (by decide +kernel) (fa_cons l119_0 fa_nil)
theorem R119 : Good NF (ruleR PR119 460 472 75 400) ⟨U119,125,1017,1644⟩ := right_ok (B := 12) (ps := [([], 1610612735), ([29], 1476395007), ([29, 27], 1610612735), ([29, 27, 29], 1610612735), ([29, 27, 29, 29], 1610612735), ([29, 27, 29, 29, 29], 2013265919), ([29, 27, 29, 29, 29, 27], 1610612735), ([29, 27, 29, 29, 29, 27, 29], 1610612735), ([29, 27, 29, 29, 29, 27, 29, 29], 1476395007), ([29, 27, 29, 29, 29, 27, 29, 29, 27], 1610612735), ([29, 27, 29, 29, 29, 27, 29, 29, 27, 29], 1610612735), ([29, 27, 29, 29, 29, 27, 29, 29, 27, 29, 29], 1610612735), ([29, 27, 29, 29, 29, 27, 29, 29, 27, 29, 29, 29], 2147483647), ([29, 27, 29, 29, 29, 27, 29, 29, 29], 2013265919), ([29, 27, 29, 29, 29, 27, 29, 29, 29, 27], 1610612735), ([29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 29], 2147483647), ([29, 29], 2013265919), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29], 1946157055), ([29, 29, 27, 29, 29, 29, 26], 2147483647), ([29, 29, 27, 29, 29, 29, 27], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29, 29, 27, 29, 29], 2147483647)]) Hd119.hk Hd119.hG (by decide) (by decide) Hd119.hU Hd119.hu (by decide) Hd119.hy (by decide +kernel) (fa_cons r119_0 (fa_cons r119_1 (fa_cons r119_2 (fa_cons r119_3 (fa_cons r119_4 (fa_cons r119_5 (fa_cons r119_6 (fa_cons r119_7 (fa_cons r119_8 (fa_cons r119_9 (fa_cons r119_10 (fa_cons r119_11 (fa_cons r119_12 (fa_cons r119_13 (fa_cons r119_14 (fa_cons r119_15 (fa_cons r119_16 (fa_cons r119_17 (fa_cons r119_18 (fa_cons r119_19 (fa_cons r119_20 (fa_cons r119_21 (fa_cons r119_22 (fa_cons r119_23 (fa_cons r119_24 fa_nil)))))))))))))))))))))))))
theorem d119 : Dead 135 75 (fun k => k = 1) p119 := dead_of (by decide) (closed_of Hd119 G119 L119 (Or.inr R119)) _ (fun k h => h) hT1
theorem Hd125 : Head 135 75 1 false p125 PR125 460 450 0 U125 250 1808 53577 694 := head_ok h125
theorem G125 : ∀ r < 840, RingOK PR125 460 450 U125 r := rings_all (rings_cat (gapC_ok Hd125.hk Hd125.hG Hd125.hU (by decide) g125_0) (rings_cat (gapC_ok Hd125.hk Hd125.hG Hd125.hU (by decide) g125_57) (rings_cat (gapC_ok Hd125.hk Hd125.hG Hd125.hU (by decide) g125_144) (rings_cat (gapC_ok Hd125.hk Hd125.hG Hd125.hU (by decide) g125_194) (rings_cat (gapC_ok Hd125.hk Hd125.hG Hd125.hU (by decide) g125_296) (rings_cat (gapC_ok Hd125.hk Hd125.hG Hd125.hU (by decide) g125_398) (rings_cat (gapC_ok Hd125.hk Hd125.hG Hd125.hU (by decide) g125_444) (rings_cat (gapC_ok Hd125.hk Hd125.hG Hd125.hU (by decide) g125_494) (rings_cat (gapC_ok Hd125.hk Hd125.hG Hd125.hU (by decide) g125_526) (rings_cat (gapC_ok Hd125.hk Hd125.hG Hd125.hU (by decide) g125_564) (gapC_ok Hd125.hk Hd125.hG Hd125.hU (by decide) g125_719)))))))))))
theorem L125 : Good NB (ruleL PR125 460 450 75) ⟨U125,0,450-0,0⟩ := left_ok (B := 7) (ps := [([], 1946157055), ([26], 1610612735), ([26, 29], 1610612735), ([26, 29, 29], 1610612735), ([26, 29, 29, 29], 2080374783), ([26, 29, 29, 29, 26], 1610612735), ([26, 29, 29, 29, 26, 29], 1610612735), ([26, 29, 29, 29, 26, 29, 29], 2147483647), ([27], 1602224127), ([27, 23], 2147483647), ([27, 29], 1610612735), ([27, 29, 29], 2147483647)]) Hd125.hk Hd125.hG (by decide) (by decide) Hd125.hU (by decide) (by decide +kernel) (fa_cons l125_0 (fa_cons l125_1 (fa_cons l125_2 (fa_cons l125_3 (fa_cons l125_4 (fa_cons l125_5 (fa_cons l125_6 (fa_cons l125_7 (fa_cons l125_8 (fa_cons l125_9 (fa_cons l125_10 (fa_cons l125_11 fa_nil))))))))))))
theorem R125 : Good NF (ruleR PR125 460 450 75 400) ⟨U125,250,694,1808⟩ := right_ok (B := 3) (ps := [([], 1476395007), ([27], 1610612735), ([27, 29], 1610612735), ([27, 29, 29], 2147483647), ([29], 2080374783), ([29, 26], 2147483647)]) Hd125.hk Hd125.hG (by decide) (by decide) Hd125.hU Hd125.hu (by decide) Hd125.hy (by decide +kernel) (fa_cons r125_0 (fa_cons r125_1 (fa_cons r125_2 (fa_cons r125_3 (fa_cons r125_4 (fa_cons r125_5 fa_nil))))))
theorem d125 : Dead 135 75 (fun k => k = 1) p125 := dead_of (by decide) (closed_of Hd125 G125 L125 (Or.inr R125)) _ (fun k h => h) hT1
theorem Hd131 : Head 135 75 1 false p131 PR131 460 442 0 U131 75 174 53553 1630 := head_ok h131
theorem G131 : ∀ r < 840, RingOK PR131 460 442 U131 r := rings_all (rings_cat (gapC_ok Hd131.hk Hd131.hG Hd131.hU (by decide) g131_0) (rings_cat (gapC_ok Hd131.hk Hd131.hG Hd131.hU (by decide) g131_346) (gapC_ok Hd131.hk Hd131.hG Hd131.hU (by decide) g131_737)))
theorem L131 : Good NB (ruleL PR131 460 442 75) ⟨U131,0,442-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd131.hk Hd131.hG (by decide) (by decide) Hd131.hU (by decide) (by decide +kernel) (fa_cons l131_0 fa_nil)
theorem R131 : Good NF (ruleR PR131 460 442 75 400) ⟨U131,75,1630,174⟩ := right_ok (B := 4) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 2147483647)]) Hd131.hk Hd131.hG (by decide) (by decide) Hd131.hU Hd131.hu (by decide) Hd131.hy (by decide +kernel) (fa_cons r131_0 (fa_cons r131_1 (fa_cons r131_2 (fa_cons r131_3 (fa_cons r131_4 fa_nil)))))
theorem d131 : Dead 135 75 (fun k => k = 1) p131 := dead_of (by decide) (closed_of Hd131 G131 L131 (Or.inr R131)) _ (fun k h => h) hT1
theorem Hd137 : Head 135 75 1 false p137 PR137 460 441 0 U137 200 1826 53787 935 := head_ok h137
theorem G137 : ∀ r < 840, RingOK PR137 460 441 U137 r := rings_all (rings_cat (gapC_ok Hd137.hk Hd137.hG Hd137.hU (by decide) g137_0) (rings_cat (gapC_ok Hd137.hk Hd137.hG Hd137.hU (by decide) g137_110) (rings_cat (gapC_ok Hd137.hk Hd137.hG Hd137.hU (by decide) g137_252) (rings_cat (gapC_ok Hd137.hk Hd137.hG Hd137.hU (by decide) g137_329) (rings_cat (gapC_ok Hd137.hk Hd137.hG Hd137.hU (by decide) g137_446) (gapC_ok Hd137.hk Hd137.hG Hd137.hU (by decide) g137_612))))))
theorem L137 : Good NB (ruleL PR137 460 441 75) ⟨U137,0,441-0,0⟩ := left_ok (B := 2) (ps := [([], 2013265919), ([27], 1476395007), ([27, 27], 2147483647), ([27, 29], 2147483647)]) Hd137.hk Hd137.hG (by decide) (by decide) Hd137.hU (by decide) (by decide +kernel) (fa_cons l137_0 (fa_cons l137_1 (fa_cons l137_2 (fa_cons l137_3 fa_nil))))
theorem R137 : Good NF (ruleR PR137 460 441 75 400) ⟨U137,200,935,1826⟩ := right_ok (B := 2) (ps := [([], 1610612735), ([29], 2013265919), ([29, 27], 2147483647)]) Hd137.hk Hd137.hG (by decide) (by decide) Hd137.hU Hd137.hu (by decide) Hd137.hy (by decide +kernel) (fa_cons r137_0 (fa_cons r137_1 (fa_cons r137_2 fa_nil)))
theorem d137 : Dead 135 75 (fun k => k = 1) p137 := dead_of (by decide) (closed_of Hd137 G137 L137 (Or.inr R137)) _ (fun k h => h) hT1
theorem Hd143 : Head 135 75 1 false p143 PR143 460 450 2 U143 75 2598 52893 920 := head_ok h143
theorem G143 : ∀ r < 840, RingOK PR143 460 450 U143 r := rings_all (rings_cat (gapC_ok Hd143.hk Hd143.hG Hd143.hU (by decide) g143_0) (rings_cat (gapC_ok Hd143.hk Hd143.hG Hd143.hU (by decide) g143_130) (rings_cat (gapC_ok Hd143.hk Hd143.hG Hd143.hU (by decide) g143_327) (rings_cat (gapC_ok Hd143.hk Hd143.hG Hd143.hU (by decide) g143_434) (gapC_ok Hd143.hk Hd143.hG Hd143.hU (by decide) g143_617)))))
theorem L143 : Good NB (ruleL PR143 460 450 75) ⟨U143,0,450-2,0⟩ := left_ok (B := 9) (ps := [([], 2013265919), ([27], 1476395007), ([27, 29], 1610612735), ([27, 29, 29], 2013265919), ([27, 29, 29, 27], 2147483647), ([27, 27], 1610612735), ([27, 27, 29], 1610612735), ([27, 27, 29, 29], 1610612735), ([27, 27, 29, 29, 29], 2013265919), ([27, 27, 29, 29, 29, 27], 1610612735), ([27, 27, 29, 29, 29, 27, 29], 1610612735), ([27, 27, 29, 29, 29, 27, 29, 29], 2013265919), ([27, 27, 29, 29, 29, 27, 29, 29, 27], 2147483647)]) Hd143.hk Hd143.hG (by decide) (by decide) Hd143.hU (by decide) (by decide +kernel) (fa_cons l143_0 (fa_cons l143_1 (fa_cons l143_2 (fa_cons l143_3 (fa_cons l143_4 (fa_cons l143_5 (fa_cons l143_6 (fa_cons l143_7 (fa_cons l143_8 (fa_cons l143_9 (fa_cons l143_10 (fa_cons l143_11 (fa_cons l143_12 fa_nil)))))))))))))
theorem R143 : Good NF (ruleR PR143 460 450 75 400) ⟨U143,75,920,2598⟩ := right_ok (B := 4) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 2147483647)]) Hd143.hk Hd143.hG (by decide) (by decide) Hd143.hU Hd143.hu (by decide) Hd143.hy (by decide +kernel) (fa_cons r143_0 (fa_cons r143_1 (fa_cons r143_2 (fa_cons r143_3 (fa_cons r143_4 fa_nil)))))
theorem d143 : Dead 135 75 (fun k => k = 1) p143 := dead_of (by decide) (closed_of Hd143 G143 L143 (Or.inr R143)) _ (fun k h => h) hT1
theorem d149 : Dead 135 75 (fun k => k = 1) p149 := deadC_ok (by decide) (by decide) s149 _ hT1
theorem Hd155 : Head 135 75 1 false p155 PR155 460 486 0 U155 75 2676 52084 1763 := head_ok h155
theorem G155 : ∀ r < 840, RingOK PR155 460 486 U155 r := rings_all (rings_cat (gapC_ok Hd155.hk Hd155.hG Hd155.hU (by decide) g155_0) (gapC_ok Hd155.hk Hd155.hG Hd155.hU (by decide) g155_362))
theorem L155 : Good NB (ruleL PR155 460 486 75) ⟨U155,0,486-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd155.hk Hd155.hG (by decide) (by decide) Hd155.hU (by decide) (by decide +kernel) (fa_cons l155_0 fa_nil)
theorem R155 : Good NF (ruleR PR155 460 486 75 400) ⟨U155,75,1763,2676⟩ := right_ok (B := 9) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29], 1610612735), ([29, 29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 29, 27, 29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29, 29, 29, 27, 29], 2147483647)]) Hd155.hk Hd155.hG (by decide) (by decide) Hd155.hU Hd155.hu (by decide) Hd155.hy (by decide +kernel) (fa_cons r155_0 (fa_cons r155_1 (fa_cons r155_2 (fa_cons r155_3 (fa_cons r155_4 (fa_cons r155_5 (fa_cons r155_6 (fa_cons r155_7 (fa_cons r155_8 (fa_cons r155_9 fa_nil))))))))))
theorem d155 : Dead 135 75 (fun k => k = 1) p155 := dead_of (by decide) (closed_of Hd155 G155 L155 (Or.inr R155)) _ (fun k h => h) hT1
theorem d161 : Dead 135 75 (fun k => k = 1) p161 := deadC_ok (by decide) (by decide) s161 _ hT1
theorem Hd167 : Head 135 75 1 false p167 PR167 460 493 0 U167 175 4945 53372 942 := head_ok h167
theorem G167 : ∀ r < 840, RingOK PR167 460 493 U167 r := rings_all (rings_cat (gapC_ok Hd167.hk Hd167.hG Hd167.hU (by decide) g167_0) (rings_cat (gapC_ok Hd167.hk Hd167.hG Hd167.hU (by decide) g167_158) (rings_cat (gapC_ok Hd167.hk Hd167.hG Hd167.hU (by decide) g167_326) (gapC_ok Hd167.hk Hd167.hG Hd167.hU (by decide) g167_518))))
theorem L167 : Good NB (ruleL PR167 460 493 75) ⟨U167,0,493-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd167.hk Hd167.hG (by decide) (by decide) Hd167.hU (by decide) (by decide +kernel) (fa_cons l167_0 fa_nil)
theorem R167 : Good NF (ruleR PR167 460 493 75 400) ⟨U167,175,942,4945⟩ := right_ok (B := 4) (ps := [([], 1608515583), ([29], 2147483647), ([21], 1610612735), ([21, 29], 1610612735), ([21, 29, 29], 2013265919), ([21, 29, 29, 27], 2147483647)]) Hd167.hk Hd167.hG (by decide) (by decide) Hd167.hU Hd167.hu (by decide) Hd167.hy (by decide +kernel) (fa_cons r167_0 (fa_cons r167_1 (fa_cons r167_2 (fa_cons r167_3 (fa_cons r167_4 (fa_cons r167_5 fa_nil))))))
theorem d167 : Dead 135 75 (fun k => k = 1) p167 := dead_of (by decide) (closed_of Hd167 G167 L167 (Or.inr R167)) _ (fun k h => h) hT1
theorem Hd173 : Head 135 75 1 false p173 PR173 460 436 0 U173 25 1862 52351 1906 := head_ok h173
theorem G173 : ∀ r < 840, RingOK PR173 460 436 U173 r := rings_all (rings_cat (gapC_ok Hd173.hk Hd173.hG Hd173.hU (by decide) g173_0) (gapC_ok Hd173.hk Hd173.hG Hd173.hU (by decide) g173_612))
theorem L173 : Good NB (ruleL PR173 460 436 75) ⟨U173,0,436-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd173.hk Hd173.hG (by decide) (by decide) Hd173.hU (by decide) (by decide +kernel) (fa_cons l173_0 fa_nil)
theorem R173 : Good NF (ruleR PR173 460 436 75 400) ⟨U173,25,1906,1862⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd173.hk Hd173.hG (by decide) (by decide) Hd173.hU Hd173.hu (by decide) Hd173.hy (by decide +kernel) (fa_cons r173_0 fa_nil)
theorem d173 : Dead 135 75 (fun k => k = 1) p173 := dead_of (by decide) (closed_of Hd173 G173 L173 (Or.inr R173)) _ (fun k h => h) hT1
theorem Hd179 : Head 135 75 1 false p179 PR179 460 426 0 U179 100 1116 51843 2404 := head_ok h179
theorem G179 : ∀ r < 840, RingOK PR179 460 426 U179 r := rings_all (rings_cat (gapC_ok Hd179.hk Hd179.hG Hd179.hU (by decide) g179_0) (gapC_ok Hd179.hk Hd179.hG Hd179.hU (by decide) g179_814))
theorem L179 : Good NB (ruleL PR179 460 426 75) ⟨U179,0,426-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd179.hk Hd179.hG (by decide) (by decide) Hd179.hU (by decide) (by decide +kernel) (fa_cons l179_0 fa_nil)
theorem R179 : Good NF (ruleR PR179 460 426 75 400) ⟨U179,100,2404,1116⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd179.hk Hd179.hG (by decide) (by decide) Hd179.hU Hd179.hu (by decide) Hd179.hy (by decide +kernel) (fa_cons r179_0 fa_nil)
theorem d179 : Dead 135 75 (fun k => k = 1) p179 := dead_of (by decide) (closed_of Hd179 G179 L179 (Or.inr R179)) _ (fun k h => h) hT1
theorem d185 : Dead 135 75 (fun k => k = 1) p185 := deadC_ok (by decide) (by decide) s185 _ hT1
theorem d191 : Dead 135 75 (fun k => k = 1) p191 := deadC_ok (by decide) (by decide) s191 _ hT1
theorem Hd197 : Head 135 75 1 false p197 PR197 460 459 0 U197 75 1136 53957 1243 := head_ok h197
theorem G197 : ∀ r < 840, RingOK PR197 460 459 U197 r := rings_all (rings_cat (gapC_ok Hd197.hk Hd197.hG Hd197.hU (by decide) g197_0) (rings_cat (gapC_ok Hd197.hk Hd197.hG Hd197.hU (by decide) g197_164) (rings_cat (gapC_ok Hd197.hk Hd197.hG Hd197.hU (by decide) g197_302) (rings_cat (gapC_ok Hd197.hk Hd197.hG Hd197.hU (by decide) g197_438) (gapC_ok Hd197.hk Hd197.hG Hd197.hU (by decide) g197_560)))))
theorem L197 : Good NB (ruleL PR197 460 459 75) ⟨U197,0,459-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd197.hk Hd197.hG (by decide) (by decide) Hd197.hU (by decide) (by decide +kernel) (fa_cons l197_0 fa_nil)
theorem R197 : Good NF (ruleR PR197 460 459 75 400) ⟨U197,75,1243,1136⟩ := right_ok (B := 12) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29], 1610612735), ([29, 29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 29, 27, 29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29, 29, 27, 29, 29], 2013265919), ([29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 29], 2147483647)]) Hd197.hk Hd197.hG (by decide) (by decide) Hd197.hU Hd197.hu (by decide) Hd197.hy (by decide +kernel) (fa_cons r197_0 (fa_cons r197_1 (fa_cons r197_2 (fa_cons r197_3 (fa_cons r197_4 (fa_cons r197_5 (fa_cons r197_6 (fa_cons r197_7 (fa_cons r197_8 (fa_cons r197_9 (fa_cons r197_10 (fa_cons r197_11 (fa_cons r197_12 fa_nil)))))))))))))
theorem d197 : Dead 135 75 (fun k => k = 1) p197 := dead_of (by decide) (closed_of Hd197 G197 L197 (Or.inr R197)) _ (fun k h => h) hT1
theorem d203 : Dead 135 75 (fun k => 2 ≤ k) p203 := deadC_ok (by decide) (by decide) s203 _ hT2
theorem Hd209 : Head 135 75 2 true p209 PR209 460 369 0 U209 125 1862 52550 2009 := head_ok h209
theorem G209 : ∀ r < 840, RingOK PR209 460 369 U209 r := rings_all (gapC_ok Hd209.hk Hd209.hG Hd209.hU (by decide) g209_0)
theorem L209 : Good NB (ruleL PR209 460 369 75) ⟨U209,0,369-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd209.hk Hd209.hG (by decide) (by decide) Hd209.hU (by decide) (by decide +kernel) (fa_cons l209_0 fa_nil)
theorem R209 : Good NF (ruleR PR209 460 369 75 400) ⟨U209,125,2009,1862⟩ := right_ok (B := 1) (ps := [([], 1610612735), ([29], 2147483647)]) Hd209.hk Hd209.hG (by decide) (by decide) Hd209.hU Hd209.hu (by decide) Hd209.hy (by decide +kernel) (fa_cons r209_0 (fa_cons r209_1 fa_nil))
theorem d209 : Dead 135 75 (fun k => 2 ≤ k) p209 := dead_of (by decide) (closed_of Hd209 G209 L209 (Or.inr R209)) _ (fun k h => h) hT2
theorem d215 : Dead 135 75 (fun k => 2 ≤ k) p215 := deadC_ok (by decide) (by decide) s215 _ hT2
theorem d221 : Dead 135 75 (fun k => 2 ≤ k) p221 := dead_of (by decide) (small_ok (by decide) (by decide) s221) _ (fun k h => h) hT2
theorem Hd227 : Head 135 75 2 true p227 PR227 460 406 0 U227 225 296 54164 929 := head_ok h227
theorem G227 : ∀ r < 840, RingOK PR227 460 406 U227 r := rings_all (rings_cat (gapC_ok Hd227.hk Hd227.hG Hd227.hU (by decide) g227_0) (rings_cat (gapC_ok Hd227.hk Hd227.hG Hd227.hU (by decide) g227_111) (rings_cat (gapC_ok Hd227.hk Hd227.hG Hd227.hU (by decide) g227_176) (rings_cat (gapC_ok Hd227.hk Hd227.hG Hd227.hU (by decide) g227_260) (rings_cat (gapC_ok Hd227.hk Hd227.hG Hd227.hU (by decide) g227_318) (rings_cat (gapC_ok Hd227.hk Hd227.hG Hd227.hU (by decide) g227_374) (rings_cat (gapC_ok Hd227.hk Hd227.hG Hd227.hU (by decide) g227_444) (rings_cat (gapC_ok Hd227.hk Hd227.hG Hd227.hU (by decide) g227_540) (gapC_ok Hd227.hk Hd227.hG Hd227.hU (by decide) g227_666)))))))))
theorem L227 : Good NB (ruleL PR227 460 406 75) ⟨U227,0,406-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd227.hk Hd227.hG (by decide) (by decide) Hd227.hU (by decide) (by decide +kernel) (fa_cons l227_0 fa_nil)
theorem R227 : Good NF (ruleR PR227 460 406 75 400) ⟨U227,225,929,296⟩ := right_ok (B := 5) (ps := [([], 1946157055), ([26], 1610612735), ([26, 29], 1610612735), ([26, 29, 29], 2013265919), ([26, 29, 29, 27], 2147483647), ([27], 1610612735), ([27, 29], 1610612735), ([27, 29, 29], 1610612735), ([27, 29, 29, 29], 2080374783), ([27, 29, 29, 29, 26], 2147483647)]) Hd227.hk Hd227.hG (by decide) (by decide) Hd227.hU Hd227.hu (by decide) Hd227.hy (by decide +kernel) (fa_cons r227_0 (fa_cons r227_1 (fa_cons r227_2 (fa_cons r227_3 (fa_cons r227_4 (fa_cons r227_5 (fa_cons r227_6 (fa_cons r227_7 (fa_cons r227_8 (fa_cons r227_9 fa_nil))))))))))
theorem d227 : Dead 135 75 (fun k => 2 ≤ k) p227 := dead_of (by decide) (closed_of Hd227 G227 L227 (Or.inr R227)) _ (fun k h => h) hT2
theorem d233 : Dead 135 75 (fun k => 2 ≤ k) p233 := dead_of (by decide) (small_ok (by decide) (by decide) s233) _ (fun k h => h) hT2
theorem Hd239 : Head 135 75 2 true p239 PR239 460 369 0 U239 75 1928 53961 1058 := head_ok h239
theorem G239 : ∀ r < 840, RingOK PR239 460 369 U239 r := rings_all (rings_cat (gapC_ok Hd239.hk Hd239.hG Hd239.hU (by decide) g239_0) (rings_cat (gapC_ok Hd239.hk Hd239.hG Hd239.hU (by decide) g239_246) (rings_cat (gapC_ok Hd239.hk Hd239.hG Hd239.hU (by decide) g239_430) (gapC_ok Hd239.hk Hd239.hG Hd239.hU (by decide) g239_795))))
theorem L239 : Good NB (ruleL PR239 460 369 75) ⟨U239,0,369-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd239.hk Hd239.hG (by decide) (by decide) Hd239.hU (by decide) (by decide +kernel) (fa_cons l239_0 fa_nil)
theorem R239 : Good NF (ruleR PR239 460 369 75 400) ⟨U239,75,1058,1928⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd239.hk Hd239.hG (by decide) (by decide) Hd239.hU Hd239.hu (by decide) Hd239.hy (by decide +kernel) (fa_cons r239_0 fa_nil)
theorem d239 : Dead 135 75 (fun k => 2 ≤ k) p239 := dead_of (by decide) (closed_of Hd239 G239 L239 (Or.inr R239)) _ (fun k h => h) hT2
theorem Hd245 : Head 135 75 2 true p245 PR245 460 371 0 U245 225 1994 53075 1948 := head_ok h245
theorem G245 : ∀ r < 840, RingOK PR245 460 371 U245 r := rings_all (rings_cat (gapC_ok Hd245.hk Hd245.hG Hd245.hU (by decide) g245_0) (rings_cat (gapC_ok Hd245.hk Hd245.hG Hd245.hU (by decide) g245_289) (gapC_ok Hd245.hk Hd245.hG Hd245.hU (by decide) g245_516)))
theorem L245 : Good NB (ruleL PR245 460 371 75) ⟨U245,0,371-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd245.hk Hd245.hG (by decide) (by decide) Hd245.hU (by decide) (by decide +kernel) (fa_cons l245_0 fa_nil)
theorem R245 : Good NF (ruleR PR245 460 371 75 400) ⟨U245,225,1948,1994⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd245.hk Hd245.hG (by decide) (by decide) Hd245.hU Hd245.hu (by decide) Hd245.hy (by decide +kernel) (fa_cons r245_0 fa_nil)
theorem d245 : Dead 135 75 (fun k => 2 ≤ k) p245 := dead_of (by decide) (closed_of Hd245 G245 L245 (Or.inr R245)) _ (fun k h => h) hT2
theorem Hd251 : Head 135 75 2 true p251 PR251 460 376 0 U251 225 3386 54184 849 := head_ok h251
theorem G251 : ∀ r < 840, RingOK PR251 460 376 U251 r := rings_all (rings_cat (gapC_ok Hd251.hk Hd251.hG Hd251.hU (by decide) g251_0) (rings_cat (gapC_ok Hd251.hk Hd251.hG Hd251.hU (by decide) g251_174) (rings_cat (gapC_ok Hd251.hk Hd251.hG Hd251.hU (by decide) g251_398) (gapC_ok Hd251.hk Hd251.hG Hd251.hU (by decide) g251_628))))
theorem L251 : Good NB (ruleL PR251 460 376 75) ⟨U251,0,376-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd251.hk Hd251.hG (by decide) (by decide) Hd251.hU (by decide) (by decide +kernel) (fa_cons l251_0 fa_nil)
theorem R251 : Good NF (ruleR PR251 460 376 75 400) ⟨U251,225,849,3386⟩ := right_ok (B := 1) (ps := [([], 2080374783), ([26], 2147483647)]) Hd251.hk Hd251.hG (by decide) (by decide) Hd251.hU Hd251.hu (by decide) Hd251.hy (by decide +kernel) (fa_cons r251_0 (fa_cons r251_1 fa_nil))
theorem d251 : Dead 135 75 (fun k => 2 ≤ k) p251 := dead_of (by decide) (closed_of Hd251 G251 L251 (Or.inr R251)) _ (fun k h => h) hT2
theorem d257 : Dead 135 75 (fun k => 2 ≤ k) p257 := dead_of (by decide) (small_ok (by decide) (by decide) s257) _ (fun k h => h) hT2
theorem Hd263 : Head 135 75 2 true p263 PR263 460 428 0 U263 150 2652 54461 676 := head_ok h263
theorem G263 : ∀ r < 840, RingOK PR263 460 428 U263 r := rings_all (rings_cat (gapC_ok Hd263.hk Hd263.hG Hd263.hU (by decide) g263_0) (rings_cat (gapC_ok Hd263.hk Hd263.hG Hd263.hU (by decide) g263_50) (rings_cat (gapC_ok Hd263.hk Hd263.hG Hd263.hU (by decide) g263_80) (rings_cat (gapC_ok Hd263.hk Hd263.hG Hd263.hU (by decide) g263_128) (rings_cat (gapC_ok Hd263.hk Hd263.hG Hd263.hU (by decide) g263_180) (rings_cat (gapC_ok Hd263.hk Hd263.hG Hd263.hU (by decide) g263_272) (rings_cat (gapC_ok Hd263.hk Hd263.hG Hd263.hU (by decide) g263_318) (rings_cat (gapC_ok Hd263.hk Hd263.hG Hd263.hU (by decide) g263_398) (rings_cat (gapC_ok Hd263.hk Hd263.hG Hd263.hU (by decide) g263_444) (rings_cat (gapC_ok Hd263.hk Hd263.hG Hd263.hU (by decide) g263_492) (rings_cat (gapC_ok Hd263.hk Hd263.hG Hd263.hU (by decide) g263_528) (rings_cat (gapC_ok Hd263.hk Hd263.hG Hd263.hU (by decide) g263_554) (gapC_ok Hd263.hk Hd263.hG Hd263.hU (by decide) g263_641)))))))))))))
theorem L263 : Good NB (ruleL PR263 460 428 75) ⟨U263,0,428-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd263.hk Hd263.hG (by decide) (by decide) Hd263.hU (by decide) (by decide +kernel) (fa_cons l263_0 fa_nil)
theorem R263 : Good NF (ruleR PR263 460 428 75 400) ⟨U263,150,676,2652⟩ := right_ok (B := 3) (ps := [([], 1476395007), ([27], 2147483647), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2147483647)]) Hd263.hk Hd263.hG (by decide) (by decide) Hd263.hU Hd263.hu (by decide) Hd263.hy (by decide +kernel) (fa_cons r263_0 (fa_cons r263_1 (fa_cons r263_2 (fa_cons r263_3 (fa_cons r263_4 fa_nil)))))
theorem d263 : Dead 135 75 (fun k => 2 ≤ k) p263 := dead_of (by decide) (closed_of Hd263 G263 L263 (Or.inr R263)) _ (fun k h => h) hT2
theorem Hd269 : Head 135 75 2 true p269 PR269 460 376 0 U269 25 974 51435 2678 := head_ok h269
theorem G269 : ∀ r < 840, RingOK PR269 460 376 U269 r := rings_all (gapC_ok Hd269.hk Hd269.hG Hd269.hU (by decide) g269_0)
theorem L269 : Good NB (ruleL PR269 460 376 75) ⟨U269,0,376-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd269.hk Hd269.hG (by decide) (by decide) Hd269.hU (by decide) (by decide +kernel) (fa_cons l269_0 fa_nil)
theorem R269 : Good NF (ruleR PR269 460 376 75 400) ⟨U269,25,2678,974⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd269.hk Hd269.hG (by decide) (by decide) Hd269.hU Hd269.hu (by decide) Hd269.hy (by decide +kernel) (fa_cons r269_0 fa_nil)
theorem d269 : Dead 135 75 (fun k => 2 ≤ k) p269 := dead_of (by decide) (closed_of Hd269 G269 L269 (Or.inr R269)) _ (fun k h => h) hT2
theorem Hd275 : Head 135 75 2 true p275 PR275 460 377 0 U275 25 974 52508 1607 := head_ok h275
theorem G275 : ∀ r < 840, RingOK PR275 460 377 U275 r := rings_all (rings_cat (gapC_ok Hd275.hk Hd275.hG Hd275.hU (by decide) g275_0) (gapC_ok Hd275.hk Hd275.hG Hd275.hU (by decide) g275_760))
theorem L275 : Good NB (ruleL PR275 460 377 75) ⟨U275,0,377-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd275.hk Hd275.hG (by decide) (by decide) Hd275.hU (by decide) (by decide +kernel) (fa_cons l275_0 fa_nil)
theorem R275 : Good NF (ruleR PR275 460 377 75 400) ⟨U275,25,1607,974⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd275.hk Hd275.hG (by decide) (by decide) Hd275.hU Hd275.hu (by decide) Hd275.hy (by decide +kernel) (fa_cons r275_0 fa_nil)
theorem d275 : Dead 135 75 (fun k => 2 ≤ k) p275 := dead_of (by decide) (closed_of Hd275 G275 L275 (Or.inr R275)) _ (fun k h => h) hT2
theorem d281 : Dead 135 75 (fun k => 2 ≤ k) p281 := dead_of (by decide) (small_ok (by decide) (by decide) s281) _ (fun k h => h) hT2
theorem Hd287 : Head 135 75 2 true p287 PR287 460 398 0 U287 150 1734 54273 804 := head_ok h287
theorem G287 : ∀ r < 840, RingOK PR287 460 398 U287 r := rings_all (rings_cat (gapC_ok Hd287.hk Hd287.hG Hd287.hU (by decide) g287_0) (rings_cat (gapC_ok Hd287.hk Hd287.hG Hd287.hU (by decide) g287_74) (rings_cat (gapC_ok Hd287.hk Hd287.hG Hd287.hU (by decide) g287_140) (rings_cat (gapC_ok Hd287.hk Hd287.hG Hd287.hU (by decide) g287_254) (rings_cat (gapC_ok Hd287.hk Hd287.hG Hd287.hU (by decide) g287_362) (rings_cat (gapC_ok Hd287.hk Hd287.hG Hd287.hU (by decide) g287_461) (gapC_ok Hd287.hk Hd287.hG Hd287.hU (by decide) g287_554)))))))
theorem L287 : Good NB (ruleL PR287 460 398 75) ⟨U287,0,398-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd287.hk Hd287.hG (by decide) (by decide) Hd287.hU (by decide) (by decide +kernel) (fa_cons l287_0 fa_nil)
theorem R287 : Good NF (ruleR PR287 460 398 75 400) ⟨U287,150,804,1734⟩ := right_ok (B := 2) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2147483647)]) Hd287.hk Hd287.hG (by decide) (by decide) Hd287.hU Hd287.hu (by decide) Hd287.hy (by decide +kernel) (fa_cons r287_0 (fa_cons r287_1 (fa_cons r287_2 fa_nil)))
theorem d287 : Dead 135 75 (fun k => 2 ≤ k) p287 := dead_of (by decide) (closed_of Hd287 G287 L287 (Or.inr R287)) _ (fun k h => h) hT2
theorem d293 : Dead 135 75 (fun k => 2 ≤ k) p293 := deadC_ok (by decide) (by decide) s293 _ hT2
theorem d299 : Dead 135 75 (fun k => 2 ≤ k) p299 := dead_of (by decide) (small_ok (by decide) (by decide) s299) _ (fun k h => h) hT2
theorem d305 : Dead 135 75 (fun k => 2 ≤ k) p305 := deadC_ok (by decide) (by decide) s305 _ hT2
theorem d311 : Dead 135 75 (fun k => 2 ≤ k) p311 := deadC_ok (by decide) (by decide) s311 _ hT2
theorem Hd317 : Head 135 75 2 true p317 PR317 460 400 0 U317 125 156 53181 1440 := head_ok h317
theorem G317 : ∀ r < 840, RingOK PR317 460 400 U317 r := rings_all (rings_cat (gapC_ok Hd317.hk Hd317.hG Hd317.hU (by decide) g317_0) (gapC_ok Hd317.hk Hd317.hG Hd317.hU (by decide) g317_486))
theorem L317 : Good NB (ruleL PR317 460 400 75) ⟨U317,0,400-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd317.hk Hd317.hG (by decide) (by decide) Hd317.hU (by decide) (by decide +kernel) (fa_cons l317_0 fa_nil)
theorem R317 : Good NF (ruleR PR317 460 400 75 400) ⟨U317,125,1440,156⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd317.hk Hd317.hG (by decide) (by decide) Hd317.hU Hd317.hu (by decide) Hd317.hy (by decide +kernel) (fa_cons r317_0 fa_nil)
theorem d317 : Dead 135 75 (fun k => 2 ≤ k) p317 := dead_of (by decide) (closed_of Hd317 G317 L317 (Or.inr R317)) _ (fun k h => h) hT2
end N7
