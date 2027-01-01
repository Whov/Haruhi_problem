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
theorem d0 : Dead 135 75 (fun k => k = 1) p0 := dead_of (by decide) (small_ok (by decide) (by decide) s0) _ (fun k h => h) hT1
theorem d6 : Dead 135 75 (fun k => k = 1) p6 := dead_of (by decide) (small_ok (by decide) (by decide) s6) _ (fun k h => h) hT1
theorem Hd12 : Head 135 75 1 false p12 PR12 460 521 0 U12 150 2190 52628 1254 := head_ok h12
theorem G12 : ∀ r < 840, RingOK PR12 460 521 U12 r := rings_all (rings_cat (gapC_ok Hd12.hk Hd12.hG Hd12.hU (by decide) g12_0) (rings_cat (gapC_ok Hd12.hk Hd12.hG Hd12.hU (by decide) g12_204) (rings_cat (gapC_ok Hd12.hk Hd12.hG Hd12.hU (by decide) g12_444) (gapC_ok Hd12.hk Hd12.hG Hd12.hU (by decide) g12_667))))
theorem L12 : Good NB (ruleL PR12 460 521 75) ⟨U12,0,521-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd12.hk Hd12.hG (by decide) (by decide) Hd12.hU (by decide) (by decide +kernel) (fa_cons l12_0 fa_nil)
theorem R12 : Good NF (ruleR PR12 460 521 75 400) ⟨U12,150,1254,2190⟩ := right_ok (B := 6) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2013265919), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29], 2147483647)]) Hd12.hk Hd12.hG (by decide) (by decide) Hd12.hU Hd12.hu (by decide) Hd12.hy (by decide +kernel) (fa_cons r12_0 (fa_cons r12_1 (fa_cons r12_2 (fa_cons r12_3 (fa_cons r12_4 (fa_cons r12_5 (fa_cons r12_6 fa_nil)))))))
theorem d12 : Dead 135 75 (fun k => k = 1) p12 := dead_of (by decide) (closed_of Hd12 G12 L12 (Or.inr R12)) _ (fun k h => h) hT1
theorem Hd18 : Head 135 75 1 false p18 PR18 460 490 0 U18 225 1490 51164 2687 := head_ok h18
theorem G18 : ∀ r < 840, RingOK PR18 460 490 U18 r := rings_all (gapC_ok Hd18.hk Hd18.hG Hd18.hU (by decide) g18_0)
theorem L18 : Good NB (ruleL PR18 460 490 75) ⟨U18,0,490-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd18.hk Hd18.hG (by decide) (by decide) Hd18.hU (by decide) (by decide +kernel) (fa_cons l18_0 fa_nil)
theorem R18 : Good NF (ruleR PR18 460 490 75 400) ⟨U18,225,2687,1490⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd18.hk Hd18.hG (by decide) (by decide) Hd18.hU Hd18.hu (by decide) Hd18.hy (by decide +kernel) (fa_cons r18_0 fa_nil)
theorem d18 : Dead 135 75 (fun k => k = 1) p18 := dead_of (by decide) (closed_of Hd18 G18 L18 (Or.inr R18)) _ (fun k h => h) hT1
theorem Hd24 : Head 135 75 1 false p24 PR24 460 457 0 U24 75 1615 51489 3709 := head_ok h24
theorem G24 : ∀ r < 840, RingOK PR24 460 457 U24 r := rings_all (gapC_ok Hd24.hk Hd24.hG Hd24.hU (by decide) g24_0)
theorem L24 : Good NB (ruleL PR24 460 457 75) ⟨U24,0,457-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd24.hk Hd24.hG (by decide) (by decide) Hd24.hU (by decide) (by decide +kernel) (fa_cons l24_0 fa_nil)
theorem R24 : Good NF (ruleR PR24 460 457 75 400) ⟨U24,75,3709,1615⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd24.hk Hd24.hG (by decide) (by decide) Hd24.hU Hd24.hu (by decide) Hd24.hy (by decide +kernel) (fa_cons r24_0 fa_nil)
theorem d24 : Dead 135 75 (fun k => k = 1) p24 := dead_of (by decide) (closed_of Hd24 G24 L24 (Or.inr R24)) _ (fun k h => h) hT1
theorem Hd30 : Head 135 75 1 false p30 PR30 460 452 0 U30 50 3770 53121 1612 := head_ok h30
theorem G30 : ∀ r < 840, RingOK PR30 460 452 U30 r := rings_all (rings_cat (gapC_ok Hd30.hk Hd30.hG Hd30.hU (by decide) g30_0) (rings_cat (gapC_ok Hd30.hk Hd30.hG Hd30.hU (by decide) g30_244) (rings_cat (gapC_ok Hd30.hk Hd30.hG Hd30.hU (by decide) g30_374) (gapC_ok Hd30.hk Hd30.hG Hd30.hU (by decide) g30_744))))
theorem L30 : Good NB (ruleL PR30 460 452 75) ⟨U30,0,452-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd30.hk Hd30.hG (by decide) (by decide) Hd30.hU (by decide) (by decide +kernel) (fa_cons l30_0 fa_nil)
theorem R30 : Good NF (ruleR PR30 460 452 75 400) ⟨U30,50,1612,3770⟩ := right_ok (B := 6) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2013265919), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29], 2147483647)]) Hd30.hk Hd30.hG (by decide) (by decide) Hd30.hU Hd30.hu (by decide) Hd30.hy (by decide +kernel) (fa_cons r30_0 (fa_cons r30_1 (fa_cons r30_2 (fa_cons r30_3 (fa_cons r30_4 (fa_cons r30_5 (fa_cons r30_6 fa_nil)))))))
theorem d30 : Dead 135 75 (fun k => k = 1) p30 := dead_of (by decide) (closed_of Hd30 G30 L30 (Or.inr R30)) _ (fun k h => h) hT1
theorem d36 : Dead 135 75 (fun k => k = 1) p36 := dead_of (by decide) (small_ok (by decide) (by decide) s36) _ (fun k h => h) hT1
theorem d42 : Dead 135 75 (fun k => k = 1) p42 := deadC_ok (by decide) (by decide) s42 _ hT1
theorem Hd48 : Head 135 75 1 false p48 PR48 460 485 0 U48 75 4094 52374 1472 := head_ok h48
theorem G48 : ∀ r < 840, RingOK PR48 460 485 U48 r := rings_all (rings_cat (gapC_ok Hd48.hk Hd48.hG Hd48.hU (by decide) g48_0) (rings_cat (gapC_ok Hd48.hk Hd48.hG Hd48.hU (by decide) g48_260) (gapC_ok Hd48.hk Hd48.hG Hd48.hU (by decide) g48_666)))
theorem L48 : Good NB (ruleL PR48 460 485 75) ⟨U48,0,485-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd48.hk Hd48.hG (by decide) (by decide) Hd48.hU (by decide) (by decide +kernel) (fa_cons l48_0 fa_nil)
theorem R48 : Good NF (ruleR PR48 460 485 75 400) ⟨U48,75,1472,4094⟩ := right_ok (B := 6) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2013265919), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29], 2147483647)]) Hd48.hk Hd48.hG (by decide) (by decide) Hd48.hU Hd48.hu (by decide) Hd48.hy (by decide +kernel) (fa_cons r48_0 (fa_cons r48_1 (fa_cons r48_2 (fa_cons r48_3 (fa_cons r48_4 (fa_cons r48_5 (fa_cons r48_6 fa_nil)))))))
theorem d48 : Dead 135 75 (fun k => k = 1) p48 := dead_of (by decide) (closed_of Hd48 G48 L48 (Or.inr R48)) _ (fun k h => h) hT1
theorem Hd54 : Head 135 75 1 false p54 PR54 460 461 0 U54 100 4154 53081 1201 := head_ok h54
theorem G54 : ∀ r < 840, RingOK PR54 460 461 U54 r := rings_all (rings_cat (gapC_ok Hd54.hk Hd54.hG Hd54.hU (by decide) g54_0) (rings_cat (gapC_ok Hd54.hk Hd54.hG Hd54.hU (by decide) g54_252) (rings_cat (gapC_ok Hd54.hk Hd54.hG Hd54.hU (by decide) g54_398) (gapC_ok Hd54.hk Hd54.hG Hd54.hU (by decide) g54_558))))
theorem L54 : Good NB (ruleL PR54 460 461 75) ⟨U54,0,461-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd54.hk Hd54.hG (by decide) (by decide) Hd54.hU (by decide) (by decide +kernel) (fa_cons l54_0 fa_nil)
theorem R54 : Good NF (ruleR PR54 460 461 75 400) ⟨U54,100,1201,4154⟩ := right_ok (B := 7) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 1610612735), ([29, 29, 29, 27, 29, 29], 2013265919), ([29, 29, 29, 27, 29, 29, 27], 2147483647)]) Hd54.hk Hd54.hG (by decide) (by decide) Hd54.hU Hd54.hu (by decide) Hd54.hy (by decide +kernel) (fa_cons r54_0 (fa_cons r54_1 (fa_cons r54_2 (fa_cons r54_3 (fa_cons r54_4 (fa_cons r54_5 (fa_cons r54_6 (fa_cons r54_7 fa_nil))))))))
theorem d54 : Dead 135 75 (fun k => k = 1) p54 := dead_of (by decide) (closed_of Hd54 G54 L54 (Or.inr R54)) _ (fun k h => h) hT1
theorem d60 : Dead 135 75 (fun k => k = 1) p60 := dead_of (by decide) (small_ok (by decide) (by decide) s60) _ (fun k h => h) hT1
theorem d66 : Dead 135 75 (fun k => k = 1) p66 := dead_of (by decide) (small_ok (by decide) (by decide) s66) _ (fun k h => h) hT1
theorem d72 : Dead 135 75 (fun k => k = 1) p72 := deadC_ok (by decide) (by decide) s72 _ hT1
theorem d78 : Dead 135 75 (fun k => k = 1) p78 := dead_of (by decide) (small_ok (by decide) (by decide) s78) _ (fun k h => h) hT1
theorem d84 : Dead 135 75 (fun k => k = 1) p84 := dead_of (by decide) (small_ok (by decide) (by decide) s84) _ (fun k h => h) hT1
theorem d90 : Dead 135 75 (fun k => k = 1) p90 := dead_of (by decide) (small_ok (by decide) (by decide) s90) _ (fun k h => h) hT1
theorem Hd96 : Head 135 75 1 false p96 PR96 460 421 0 U96 75 800 51289 3873 := head_ok h96
theorem G96 : ∀ r < 840, RingOK PR96 460 421 U96 r := rings_all (gapC_ok Hd96.hk Hd96.hG Hd96.hU (by decide) g96_0)
theorem L96 : Good NB (ruleL PR96 460 421 75) ⟨U96,0,421-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd96.hk Hd96.hG (by decide) (by decide) Hd96.hU (by decide) (by decide +kernel) (fa_cons l96_0 fa_nil)
theorem R96 : Good NF (ruleR PR96 460 421 75 400) ⟨U96,75,3873,800⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd96.hk Hd96.hG (by decide) (by decide) Hd96.hU Hd96.hu (by decide) Hd96.hy (by decide +kernel) (fa_cons r96_0 fa_nil)
theorem d96 : Dead 135 75 (fun k => k = 1) p96 := dead_of (by decide) (closed_of Hd96 G96 L96 (Or.inr R96)) _ (fun k h => h) hT1
theorem d102 : Dead 135 75 (fun k => k = 1) p102 := deadC_ok (by decide) (by decide) s102 _ hT1
theorem Hd108 : Head 135 75 1 false p108 PR108 460 406 0 U108 300 360 51720 3427 := head_ok h108
theorem G108 : ∀ r < 840, RingOK PR108 460 406 U108 r := rings_all (gapC_ok Hd108.hk Hd108.hG Hd108.hU (by decide) g108_0)
theorem L108 : Good NB (ruleL PR108 460 406 75) ⟨U108,0,406-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd108.hk Hd108.hG (by decide) (by decide) Hd108.hU (by decide) (by decide +kernel) (fa_cons l108_0 fa_nil)
theorem R108 : Good NF (ruleR PR108 460 406 75 400) ⟨U108,300,3427,360⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd108.hk Hd108.hG (by decide) (by decide) Hd108.hU Hd108.hu (by decide) Hd108.hy (by decide +kernel) (fa_cons r108_0 fa_nil)
theorem d108 : Dead 135 75 (fun k => k = 1) p108 := dead_of (by decide) (closed_of Hd108 G108 L108 (Or.inr R108)) _ (fun k h => h) hT1
theorem d114 : Dead 135 75 (fun k => k = 1) p114 := dead_of (by decide) (small_ok (by decide) (by decide) s114) _ (fun k h => h) hT1
theorem Hd120 : Head 135 75 1 false p120 PR120 460 441 0 U120 175 558 51609 2653 := head_ok h120
theorem G120 : ∀ r < 840, RingOK PR120 460 441 U120 r := rings_all (rings_cat (gapC_ok Hd120.hk Hd120.hG Hd120.hU (by decide) g120_0) (gapC_ok Hd120.hk Hd120.hG Hd120.hU (by decide) g120_617))
theorem L120 : Good NB (ruleL PR120 460 441 75) ⟨U120,0,441-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd120.hk Hd120.hG (by decide) (by decide) Hd120.hU (by decide) (by decide +kernel) (fa_cons l120_0 fa_nil)
theorem R120 : Good NF (ruleR PR120 460 441 75 400) ⟨U120,175,2653,558⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd120.hk Hd120.hG (by decide) (by decide) Hd120.hU Hd120.hu (by decide) Hd120.hy (by decide +kernel) (fa_cons r120_0 fa_nil)
theorem d120 : Dead 135 75 (fun k => k = 1) p120 := dead_of (by decide) (closed_of Hd120 G120 L120 (Or.inr R120)) _ (fun k h => h) hT1
theorem Hd126 : Head 135 75 1 false p126 PR126 460 424 0 U126 50 2696 52559 2146 := head_ok h126
theorem G126 : ∀ r < 840, RingOK PR126 460 424 U126 r := rings_all (rings_cat (gapC_ok Hd126.hk Hd126.hG Hd126.hU (by decide) g126_0) (gapC_ok Hd126.hk Hd126.hG Hd126.hU (by decide) g126_542))
theorem L126 : Good NB (ruleL PR126 460 424 75) ⟨U126,0,424-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd126.hk Hd126.hG (by decide) (by decide) Hd126.hU (by decide) (by decide +kernel) (fa_cons l126_0 fa_nil)
theorem R126 : Good NF (ruleR PR126 460 424 75 400) ⟨U126,50,2146,2696⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd126.hk Hd126.hG (by decide) (by decide) Hd126.hU Hd126.hu (by decide) Hd126.hy (by decide +kernel) (fa_cons r126_0 fa_nil)
theorem d126 : Dead 135 75 (fun k => k = 1) p126 := dead_of (by decide) (closed_of Hd126 G126 L126 (Or.inr R126)) _ (fun k h => h) hT1
theorem Hd132 : Head 135 75 1 false p132 PR132 460 383 0 U132 125 3894 52741 1923 := head_ok h132
theorem G132 : ∀ r < 840, RingOK PR132 460 383 U132 r := rings_all (rings_cat (gapC_ok Hd132.hk Hd132.hG Hd132.hU (by decide) g132_0) (gapC_ok Hd132.hk Hd132.hG Hd132.hU (by decide) g132_351))
theorem L132 : Good NB (ruleL PR132 460 383 75) ⟨U132,0,383-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd132.hk Hd132.hG (by decide) (by decide) Hd132.hU (by decide) (by decide +kernel) (fa_cons l132_0 fa_nil)
theorem R132 : Good NF (ruleR PR132 460 383 75 400) ⟨U132,125,1923,3894⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd132.hk Hd132.hG (by decide) (by decide) Hd132.hU Hd132.hu (by decide) Hd132.hy (by decide +kernel) (fa_cons r132_0 fa_nil)
theorem d132 : Dead 135 75 (fun k => k = 1) p132 := dead_of (by decide) (closed_of Hd132 G132 L132 (Or.inr R132)) _ (fun k h => h) hT1
theorem Hd138 : Head 135 75 1 false p138 PR138 460 441 0 U138 50 4022 52311 2411 := head_ok h138
theorem G138 : ∀ r < 840, RingOK PR138 460 441 U138 r := rings_all (rings_cat (gapC_ok Hd138.hk Hd138.hG Hd138.hU (by decide) g138_0) (gapC_ok Hd138.hk Hd138.hG Hd138.hU (by decide) g138_626))
theorem L138 : Good NB (ruleL PR138 460 441 75) ⟨U138,0,441-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd138.hk Hd138.hG (by decide) (by decide) Hd138.hU (by decide) (by decide +kernel) (fa_cons l138_0 fa_nil)
theorem R138 : Good NF (ruleR PR138 460 441 75 400) ⟨U138,50,2411,4022⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd138.hk Hd138.hG (by decide) (by decide) Hd138.hU Hd138.hu (by decide) Hd138.hy (by decide +kernel) (fa_cons r138_0 fa_nil)
theorem d138 : Dead 135 75 (fun k => k = 1) p138 := dead_of (by decide) (closed_of Hd138 G138 L138 (Or.inr R138)) _ (fun k h => h) hT1
theorem Hd144 : Head 135 75 1 false p144 PR144 460 424 0 U144 25 1766 50648 3597 := head_ok h144
theorem G144 : ∀ r < 840, RingOK PR144 460 424 U144 r := rings_all (gapC_ok Hd144.hk Hd144.hG Hd144.hU (by decide) g144_0)
theorem L144 : Good NB (ruleL PR144 460 424 75) ⟨U144,0,424-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd144.hk Hd144.hG (by decide) (by decide) Hd144.hU (by decide) (by decide +kernel) (fa_cons l144_0 fa_nil)
theorem R144 : Good NF (ruleR PR144 460 424 75 400) ⟨U144,25,3597,1766⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd144.hk Hd144.hG (by decide) (by decide) Hd144.hU Hd144.hu (by decide) Hd144.hy (by decide +kernel) (fa_cons r144_0 fa_nil)
theorem d144 : Dead 135 75 (fun k => k = 1) p144 := dead_of (by decide) (closed_of Hd144 G144 L144 (Or.inr R144)) _ (fun k h => h) hT1
theorem d150 : Dead 135 75 (fun k => k = 1) p150 := deadC_ok (by decide) (by decide) s150 _ hT1
theorem d156 : Dead 135 75 (fun k => k = 1) p156 := dead_of (by decide) (small_ok (by decide) (by decide) s156) _ (fun k h => h) hT1
theorem Hd162 : Head 135 75 1 false p162 PR162 460 476 0 U162 100 2718 53248 1049 := head_ok h162
theorem G162 : ∀ r < 840, RingOK PR162 460 476 U162 r := rings_all (rings_cat (gapC_ok Hd162.hk Hd162.hG Hd162.hU (by decide) g162_0) (rings_cat (gapC_ok Hd162.hk Hd162.hG Hd162.hU (by decide) g162_146) (rings_cat (gapC_ok Hd162.hk Hd162.hG Hd162.hU (by decide) g162_314) (rings_cat (gapC_ok Hd162.hk Hd162.hG Hd162.hU (by decide) g162_422) (gapC_ok Hd162.hk Hd162.hG Hd162.hU (by decide) g162_655)))))
theorem L162 : Good NB (ruleL PR162 460 476 75) ⟨U162,0,476-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd162.hk Hd162.hG (by decide) (by decide) Hd162.hU (by decide) (by decide +kernel) (fa_cons l162_0 fa_nil)
theorem R162 : Good NF (ruleR PR162 460 476 75 400) ⟨U162,100,1049,2718⟩ := right_ok (B := 2) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2147483647)]) Hd162.hk Hd162.hG (by decide) (by decide) Hd162.hU Hd162.hu (by decide) Hd162.hy (by decide +kernel) (fa_cons r162_0 (fa_cons r162_1 (fa_cons r162_2 fa_nil)))
theorem d162 : Dead 135 75 (fun k => k = 1) p162 := dead_of (by decide) (closed_of Hd162 G162 L162 (Or.inr R162)) _ (fun k h => h) hT1
theorem d168 : Dead 135 75 (fun k => k = 1) p168 := deadC_ok (by decide) (by decide) s168 _ hT1
theorem Hd174 : Head 135 75 1 false p174 PR174 460 474 0 U174 50 1742 53377 1378 := head_ok h174
theorem G174 : ∀ r < 840, RingOK PR174 460 474 U174 r := rings_all (rings_cat (gapC_ok Hd174.hk Hd174.hG Hd174.hU (by decide) g174_0) (rings_cat (gapC_ok Hd174.hk Hd174.hG Hd174.hU (by decide) g174_84) (rings_cat (gapC_ok Hd174.hk Hd174.hG Hd174.hU (by decide) g174_206) (rings_cat (gapC_ok Hd174.hk Hd174.hG Hd174.hU (by decide) g174_324) (rings_cat (gapC_ok Hd174.hk Hd174.hG Hd174.hU (by decide) g174_486) (gapC_ok Hd174.hk Hd174.hG Hd174.hU (by decide) g174_719))))))
theorem L174 : Good NB (ruleL PR174 460 474 75) ⟨U174,0,474-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd174.hk Hd174.hG (by decide) (by decide) Hd174.hU (by decide) (by decide +kernel) (fa_cons l174_0 fa_nil)
theorem R174 : Good NF (ruleR PR174 460 474 75 400) ⟨U174,50,1378,1742⟩ := right_ok (B := 6) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2013265919), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29], 2147483647)]) Hd174.hk Hd174.hG (by decide) (by decide) Hd174.hU Hd174.hu (by decide) Hd174.hy (by decide +kernel) (fa_cons r174_0 (fa_cons r174_1 (fa_cons r174_2 (fa_cons r174_3 (fa_cons r174_4 (fa_cons r174_5 (fa_cons r174_6 fa_nil)))))))
theorem d174 : Dead 135 75 (fun k => k = 1) p174 := dead_of (by decide) (closed_of Hd174 G174 L174 (Or.inr R174)) _ (fun k h => h) hT1
theorem Hd180 : Head 135 75 1 false p180 PR180 460 397 0 U180 25 2336 51132 3086 := head_ok h180
theorem G180 : ∀ r < 840, RingOK PR180 460 397 U180 r := rings_all (gapC_ok Hd180.hk Hd180.hG Hd180.hU (by decide) g180_0)
theorem L180 : Good NB (ruleL PR180 460 397 75) ⟨U180,0,397-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd180.hk Hd180.hG (by decide) (by decide) Hd180.hU (by decide) (by decide +kernel) (fa_cons l180_0 fa_nil)
theorem R180 : Good NF (ruleR PR180 460 397 75 400) ⟨U180,25,3086,2336⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd180.hk Hd180.hG (by decide) (by decide) Hd180.hU Hd180.hu (by decide) Hd180.hy (by decide +kernel) (fa_cons r180_0 fa_nil)
theorem d180 : Dead 135 75 (fun k => k = 1) p180 := dead_of (by decide) (closed_of Hd180 G180 L180 (Or.inr R180)) _ (fun k h => h) hT1
theorem d186 : Dead 135 75 (fun k => k = 1) p186 := dead_of (by decide) (small_ok (by decide) (by decide) s186) _ (fun k h => h) hT1
theorem d192 : Dead 135 75 (fun k => k = 1) p192 := deadC_ok (by decide) (by decide) s192 _ hT1
theorem Hd198 : Head 135 75 1 false p198 PR198 460 436 0 U198 175 314 51628 2629 := head_ok h198
theorem G198 : ∀ r < 840, RingOK PR198 460 436 U198 r := rings_all (gapC_ok Hd198.hk Hd198.hG Hd198.hU (by decide) g198_0)
theorem L198 : Good NB (ruleL PR198 460 436 75) ⟨U198,0,436-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd198.hk Hd198.hG (by decide) (by decide) Hd198.hU (by decide) (by decide +kernel) (fa_cons l198_0 fa_nil)
theorem R198 : Good NF (ruleR PR198 460 436 75 400) ⟨U198,175,2629,314⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd198.hk Hd198.hG (by decide) (by decide) Hd198.hU Hd198.hu (by decide) Hd198.hy (by decide +kernel) (fa_cons r198_0 fa_nil)
theorem d198 : Dead 135 75 (fun k => k = 1) p198 := dead_of (by decide) (closed_of Hd198 G198 L198 (Or.inr R198)) _ (fun k h => h) hT1
theorem Hd204 : Head 135 75 2 true p204 PR204 460 361 0 U204 75 1496 51836 3167 := head_ok h204
theorem G204 : ∀ r < 840, RingOK PR204 460 361 U204 r := rings_all (gapC_ok Hd204.hk Hd204.hG Hd204.hU (by decide) g204_0)
theorem L204 : Good NB (ruleL PR204 460 361 75) ⟨U204,0,361-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd204.hk Hd204.hG (by decide) (by decide) Hd204.hU (by decide) (by decide +kernel) (fa_cons l204_0 fa_nil)
theorem R204 : Good NF (ruleR PR204 460 361 75 400) ⟨U204,75,3167,1496⟩ := right_ok (B := 2) (ps := [([], 1610612735), ([29], 2013265919), ([29, 27], 2147483647)]) Hd204.hk Hd204.hG (by decide) (by decide) Hd204.hU Hd204.hu (by decide) Hd204.hy (by decide +kernel) (fa_cons r204_0 (fa_cons r204_1 (fa_cons r204_2 fa_nil)))
theorem d204 : Dead 135 75 (fun k => 2 ≤ k) p204 := dead_of (by decide) (closed_of Hd204 G204 L204 (Or.inr R204)) _ (fun k h => h) hT2
theorem Hd210 : Head 135 75 2 true p210 PR210 460 401 0 U210 75 3084 52512 2571 := head_ok h210
theorem G210 : ∀ r < 840, RingOK PR210 460 401 U210 r := rings_all (gapC_ok Hd210.hk Hd210.hG Hd210.hU (by decide) g210_0)
theorem L210 : Good NB (ruleL PR210 460 401 75) ⟨U210,0,401-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd210.hk Hd210.hG (by decide) (by decide) Hd210.hU (by decide) (by decide +kernel) (fa_cons l210_0 fa_nil)
theorem R210 : Good NF (ruleR PR210 460 401 75 400) ⟨U210,75,2571,3084⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd210.hk Hd210.hG (by decide) (by decide) Hd210.hU Hd210.hu (by decide) Hd210.hy (by decide +kernel) (fa_cons r210_0 fa_nil)
theorem d210 : Dead 135 75 (fun k => 2 ≤ k) p210 := dead_of (by decide) (closed_of Hd210 G210 L210 (Or.inr R210)) _ (fun k h => h) hT2
theorem d216 : Dead 135 75 (fun k => 2 ≤ k) p216 := deadC_ok (by decide) (by decide) s216 _ hT2
theorem Hd222 : Head 135 75 2 true p222 PR222 460 361 0 U222 75 4836 52460 2543 := head_ok h222
theorem G222 : ∀ r < 840, RingOK PR222 460 361 U222 r := rings_all (gapC_ok Hd222.hk Hd222.hG Hd222.hU (by decide) g222_0)
theorem L222 : Good NB (ruleL PR222 460 361 75) ⟨U222,0,361-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd222.hk Hd222.hG (by decide) (by decide) Hd222.hU (by decide) (by decide +kernel) (fa_cons l222_0 fa_nil)
theorem R222 : Good NF (ruleR PR222 460 361 75 400) ⟨U222,75,2543,4836⟩ := right_ok (B := 6) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2013265919), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 2013265919), ([29, 29, 27, 29, 29, 27], 2147483647)]) Hd222.hk Hd222.hG (by decide) (by decide) Hd222.hU Hd222.hu (by decide) Hd222.hy (by decide +kernel) (fa_cons r222_0 (fa_cons r222_1 (fa_cons r222_2 (fa_cons r222_3 (fa_cons r222_4 (fa_cons r222_5 (fa_cons r222_6 fa_nil)))))))
theorem d222 : Dead 135 75 (fun k => 2 ≤ k) p222 := dead_of (by decide) (closed_of Hd222 G222 L222 (Or.inr R222)) _ (fun k h => h) hT2
theorem Hd228 : Head 135 75 2 true p228 PR228 460 381 0 U228 75 3728 52868 2175 := head_ok h228
theorem G228 : ∀ r < 840, RingOK PR228 460 381 U228 r := rings_all (rings_cat (gapC_ok Hd228.hk Hd228.hG Hd228.hU (by decide) g228_0) (rings_cat (gapC_ok Hd228.hk Hd228.hG Hd228.hU (by decide) g228_206) (rings_cat (gapC_ok Hd228.hk Hd228.hG Hd228.hU (by decide) g228_381) (gapC_ok Hd228.hk Hd228.hG Hd228.hU (by decide) g228_617))))
theorem L228 : Good NB (ruleL PR228 460 381 75) ⟨U228,0,381-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd228.hk Hd228.hG (by decide) (by decide) Hd228.hU (by decide) (by decide +kernel) (fa_cons l228_0 fa_nil)
theorem R228 : Good NF (ruleR PR228 460 381 75 400) ⟨U228,75,2175,3728⟩ := right_ok (B := 5) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 1610612735), ([29, 29, 29], 2013265919), ([29, 29, 29, 27], 1610612735), ([29, 29, 29, 27, 29], 2147483647)]) Hd228.hk Hd228.hG (by decide) (by decide) Hd228.hU Hd228.hu (by decide) Hd228.hy (by decide +kernel) (fa_cons r228_0 (fa_cons r228_1 (fa_cons r228_2 (fa_cons r228_3 (fa_cons r228_4 (fa_cons r228_5 fa_nil))))))
theorem d228 : Dead 135 75 (fun k => 2 ≤ k) p228 := dead_of (by decide) (closed_of Hd228 G228 L228 (Or.inr R228)) _ (fun k h => h) hT2
theorem Hd234 : Head 135 75 2 true p234 PR234 460 371 0 U234 75 1928 49770 5253 := head_ok h234
theorem G234 : ∀ r < 840, RingOK PR234 460 371 U234 r := rings_all (gapC_ok Hd234.hk Hd234.hG Hd234.hU (by decide) g234_0)
theorem L234 : Good NB (ruleL PR234 460 371 75) ⟨U234,0,371-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd234.hk Hd234.hG (by decide) (by decide) Hd234.hU (by decide) (by decide +kernel) (fa_cons l234_0 fa_nil)
theorem R234 : Good NF (ruleR PR234 460 371 75 400) ⟨U234,75,5253,1928⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd234.hk Hd234.hG (by decide) (by decide) Hd234.hU Hd234.hu (by decide) Hd234.hy (by decide +kernel) (fa_cons r234_0 fa_nil)
theorem d234 : Dead 135 75 (fun k => 2 ≤ k) p234 := dead_of (by decide) (closed_of Hd234 G234 L234 (Or.inr R234)) _ (fun k h => h) hT2
theorem Hd240 : Head 135 75 2 true p240 PR240 460 379 0 U240 200 1734 52928 1651 := head_ok h240
theorem G240 : ∀ r < 840, RingOK PR240 460 379 U240 r := rings_all (rings_cat (gapC_ok Hd240.hk Hd240.hG Hd240.hU (by decide) g240_0) (rings_cat (gapC_ok Hd240.hk Hd240.hG Hd240.hU (by decide) g240_296) (gapC_ok Hd240.hk Hd240.hG Hd240.hU (by decide) g240_557)))
theorem L240 : Good NB (ruleL PR240 460 379 75) ⟨U240,0,379-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd240.hk Hd240.hG (by decide) (by decide) Hd240.hU (by decide) (by decide +kernel) (fa_cons l240_0 fa_nil)
theorem R240 : Good NF (ruleR PR240 460 379 75 400) ⟨U240,200,1651,1734⟩ := right_ok (B := 5) (ps := [([], 2013265919), ([27], 1610612735), ([27, 29], 1610612735), ([27, 29, 29], 1610612735), ([27, 29, 29, 29], 2080374783), ([27, 29, 29, 29, 26], 2147483647)]) Hd240.hk Hd240.hG (by decide) (by decide) Hd240.hU Hd240.hu (by decide) Hd240.hy (by decide +kernel) (fa_cons r240_0 (fa_cons r240_1 (fa_cons r240_2 (fa_cons r240_3 (fa_cons r240_4 (fa_cons r240_5 fa_nil))))))
theorem d240 : Dead 135 75 (fun k => 2 ≤ k) p240 := dead_of (by decide) (closed_of Hd240 G240 L240 (Or.inr R240)) _ (fun k h => h) hT2
theorem d246 : Dead 135 75 (fun k => 2 ≤ k) p246 := deadC_ok (by decide) (by decide) s246 _ hT2
theorem Hd252 : Head 135 75 2 true p252 PR252 460 361 0 U252 75 2462 52778 2225 := head_ok h252
theorem G252 : ∀ r < 840, RingOK PR252 460 361 U252 r := rings_all (rings_cat (gapC_ok Hd252.hk Hd252.hG Hd252.hU (by decide) g252_0) (gapC_ok Hd252.hk Hd252.hG Hd252.hU (by decide) g252_488))
theorem L252 : Good NB (ruleL PR252 460 361 75) ⟨U252,0,361-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd252.hk Hd252.hG (by decide) (by decide) Hd252.hU (by decide) (by decide +kernel) (fa_cons l252_0 fa_nil)
theorem R252 : Good NF (ruleR PR252 460 361 75 400) ⟨U252,75,2225,2462⟩ := right_ok (B := 0) (ps := [([], 2147483647)]) Hd252.hk Hd252.hG (by decide) (by decide) Hd252.hU Hd252.hu (by decide) Hd252.hy (by decide +kernel) (fa_cons r252_0 fa_nil)
theorem d252 : Dead 135 75 (fun k => 2 ≤ k) p252 := dead_of (by decide) (closed_of Hd252 G252 L252 (Or.inr R252)) _ (fun k h => h) hT2
theorem d258 : Dead 135 75 (fun k => 2 ≤ k) p258 := deadC_ok (by decide) (by decide) s258 _ hT2
theorem Hd264 : Head 135 75 2 true p264 PR264 460 428 0 U264 75 1754 53768 1369 := head_ok h264
theorem G264 : ∀ r < 840, RingOK PR264 460 428 U264 r := rings_all (rings_cat (gapC_ok Hd264.hk Hd264.hG Hd264.hU (by decide) g264_0) (rings_cat (gapC_ok Hd264.hk Hd264.hG Hd264.hU (by decide) g264_134) (rings_cat (gapC_ok Hd264.hk Hd264.hG Hd264.hU (by decide) g264_320) (rings_cat (gapC_ok Hd264.hk Hd264.hG Hd264.hU (by decide) g264_504) (gapC_ok Hd264.hk Hd264.hG Hd264.hU (by decide) g264_661)))))
theorem L264 : Good NB (ruleL PR264 460 428 75) ⟨U264,0,428-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd264.hk Hd264.hG (by decide) (by decide) Hd264.hU (by decide) (by decide +kernel) (fa_cons l264_0 fa_nil)
theorem R264 : Good NF (ruleR PR264 460 428 75 400) ⟨U264,75,1369,1754⟩ := right_ok (B := 2) (ps := [([], 1610612735), ([29], 1610612735), ([29, 29], 2147483647)]) Hd264.hk Hd264.hG (by decide) (by decide) Hd264.hU Hd264.hu (by decide) Hd264.hy (by decide +kernel) (fa_cons r264_0 (fa_cons r264_1 (fa_cons r264_2 fa_nil)))
theorem d264 : Dead 135 75 (fun k => 2 ≤ k) p264 := dead_of (by decide) (closed_of Hd264 G264 L264 (Or.inr R264)) _ (fun k h => h) hT2
theorem d270 : Dead 135 75 (fun k => 2 ≤ k) p270 := dead_of (by decide) (small_ok (by decide) (by decide) s270) _ (fun k h => h) hT2
theorem d276 : Dead 135 75 (fun k => 2 ≤ k) p276 := dead_of (by decide) (small_ok (by decide) (by decide) s276) _ (fun k h => h) hT2
theorem d282 : Dead 135 75 (fun k => 2 ≤ k) p282 := dead_of (by decide) (small_ok (by decide) (by decide) s282) _ (fun k h => h) hT2
theorem Hd288 : Head 135 75 2 true p288 PR288 460 400 0 U288 75 3902 54429 652 := head_ok h288
theorem G288 : ∀ r < 840, RingOK PR288 460 400 U288 r := rings_all (rings_cat (gapC_ok Hd288.hk Hd288.hG Hd288.hU (by decide) g288_0) (rings_cat (gapC_ok Hd288.hk Hd288.hG Hd288.hU (by decide) g288_68) (rings_cat (gapC_ok Hd288.hk Hd288.hG Hd288.hU (by decide) g288_128) (rings_cat (gapC_ok Hd288.hk Hd288.hG Hd288.hU (by decide) g288_247) (rings_cat (gapC_ok Hd288.hk Hd288.hG Hd288.hU (by decide) g288_318) (rings_cat (gapC_ok Hd288.hk Hd288.hG Hd288.hU (by decide) g288_416) (rings_cat (gapC_ok Hd288.hk Hd288.hG Hd288.hU (by decide) g288_496) (gapC_ok Hd288.hk Hd288.hG Hd288.hU (by decide) g288_594))))))))
theorem L288 : Good NB (ruleL PR288 460 400 75) ⟨U288,0,400-0,0⟩ := left_ok (B := 1) (ps := [([], 2013265919), ([27], 2147483647)]) Hd288.hk Hd288.hG (by decide) (by decide) Hd288.hU (by decide) (by decide +kernel) (fa_cons l288_0 (fa_cons l288_1 fa_nil))
theorem R288 : Good NF (ruleR PR288 460 400 75 400) ⟨U288,75,652,3902⟩ := right_ok (B := 7) (ps := [([], 1602224127), ([23], 2147483647), ([29], 1610612735), ([29, 29], 2013265919), ([29, 29, 27], 1610612735), ([29, 29, 27, 29], 1610612735), ([29, 29, 27, 29, 29], 1610612735), ([29, 29, 27, 29, 29, 29], 2013265919), ([29, 29, 27, 29, 29, 29, 27], 2147483647)]) Hd288.hk Hd288.hG (by decide) (by decide) Hd288.hU Hd288.hu (by decide) Hd288.hy (by decide +kernel) (fa_cons r288_0 (fa_cons r288_1 (fa_cons r288_2 (fa_cons r288_3 (fa_cons r288_4 (fa_cons r288_5 (fa_cons r288_6 (fa_cons r288_7 (fa_cons r288_8 fa_nil)))))))))
theorem d288 : Dead 135 75 (fun k => 2 ≤ k) p288 := dead_of (by decide) (closed_of Hd288 G288 L288 (Or.inr R288)) _ (fun k h => h) hT2
theorem d294 : Dead 135 75 (fun k => 2 ≤ k) p294 := deadC_ok (by decide) (by decide) s294 _ hT2
theorem d300 : Dead 135 75 (fun k => 2 ≤ k) p300 := dead_of (by decide) (small_ok (by decide) (by decide) s300) _ (fun k h => h) hT2
theorem d306 : Dead 135 75 (fun k => 2 ≤ k) p306 := dead_of (by decide) (small_ok (by decide) (by decide) s306) _ (fun k h => h) hT2
theorem d312 : Dead 135 75 (fun k => 2 ≤ k) p312 := dead_of (by decide) (small_ok (by decide) (by decide) s312) _ (fun k h => h) hT2
theorem d318 : Dead 135 75 (fun k => 2 ≤ k) p318 := deadC_ok (by decide) (by decide) s318 _ hT2
end N7
