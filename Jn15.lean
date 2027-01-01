import Tgt
import Nums0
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
import Ev139
import Ev140
import Ev141
import Ev142
import Ev143
import Ev144
import Ev145
import Ev146
import Ev147
import Ev148
import Ev149
import Ev150
import Ev151
import Ev152
import Ev153
import Ev154
import Ev155
import Ev156
import Ev157
import Ev158
import Ev159
import Ev160
import Ev161
import Ev162
import Ev163
import Ev164
import Ev165
import Ev166
import Ev167
import Ev168
import Ev169
import Ev170
import Ev171
import Ev172
import Ev173
import Ev174
import Ev175
import Ev176
import Ev177
import Ev178
import Ev179
import Ev180
import Ev181
import Ev182
import Ev183
import Ev184
import Ev185
import Ev186
import Ev187
import Ev188
import Ev189
import Ev190
import Ev191
import Ev192
import Ev193
import Ev194
import Ev195
import Ev196
import Ev197
import Ev198
import Ev199
import Ev200
import Ev201
import Ev202
import Ev203
import Ev204
import Ev205
import Ev206
import Ev207
import Ev208
import Ev209
import Ev210
import Ev211
import Ev212
import Ev213
import Ev214
import Ev215
import Ev216
import Ev217
import Ev218
import Ev219
import Ev220
import Ev221
import Ev222
import Ev223
import Ev224
import Ev225
import Ev226
import Ev227
import Ev228
import Ev229
import Ev230
import Ev231
import Ev232
import Lv15
set_option maxRecDepth 1000000
set_option Elab.async false
namespace N7
theorem Hd15 : Head 136 71 1 true p15 PR15 1150 1034 0 U15 161 420 135443 2442 := head_ok h15
theorem G15 : ∀ r < 840, RingOK PR15 1150 1034 U15 r := rings_all (gapC_ok Hd15.hk Hd15.hG Hd15.hU (by decide) g15_0)
theorem L15 : Good NB (ruleL PR15 1150 1034 71) ⟨U15,0,1034-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd15.hk Hd15.hG (by decide) (by decide) Hd15.hU (by decide) (by decide +kernel) (fa_cons l15_0 fa_nil)
theorem R15 : ∀ t ∈ ([([], 4294967295)] : List (List Nat × Nat)), RightOn 71 360 PR15 1150 1034 U15 161 2442 420 t.1 t.2 := (rights_ok Hd15.hk Hd15.hG (by decide) (by decide) Hd15.hU Hd15.hu (by decide) Hd15.hy r15_0)
theorem d15 : ∀ l ∈ ([([29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 26, 5, 21, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := deads (by decide) (closed_of Hd15 G15 L15) R15 hT
theorem d43 : ∀ l ∈ ([([29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 25, 23, 29, 27, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := small_ok (by decide) (by decide) s43 hT
theorem d71 : ∀ l ∈ ([([29, 29, 29, 27, 29, 29, 29, 27, 26, 29, 29, 29, 29, 26, 29, 29, 27, 29, 29, 27, 29, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := small_ok (by decide) (by decide) s71 hT
theorem d99 : ∀ l ∈ ([([29, 29, 29, 27, 29, 29, 29, 27, 10, 28, 3, 29, 29, 27, 29, 29, 29, 27, 27, 29, 29, 29, 27, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := small_ok (by decide) (by decide) s99 hT
theorem d127 : ∀ l ∈ ([([29, 29, 29, 27, 29, 29, 29, 26, 29, 29, 29, 26, 29, 27, 29, 29, 29, 27, 27, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := small_ok (by decide) (by decide) s127 hT
theorem d155 : ∀ l ∈ ([([29, 29, 29, 27, 29, 29, 29, 26, 27, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := small_ok (by decide) (by decide) s155 hT
theorem Hd183 : Head 136 71 1 true p183 PR183 1066 1033 0 U183 48 2336 122603 3153 := head_ok h183
theorem G183 : ∀ r < 840, RingOK PR183 1066 1033 U183 r := rings_all (gapC_ok Hd183.hk Hd183.hG Hd183.hU (by decide) g183_0)
theorem L183 : Good NB (ruleL PR183 1066 1033 71) ⟨U183,0,1033-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd183.hk Hd183.hG (by decide) (by decide) Hd183.hU (by decide) (by decide +kernel) (fa_cons l183_0 fa_nil)
theorem R183 : ∀ t ∈ ([([], 4294967295)] : List (List Nat × Nat)), RightOn 71 360 PR183 1066 1033 U183 48 3153 2336 t.1 t.2 := (rights_ok Hd183.hk Hd183.hG (by decide) (by decide) Hd183.hU Hd183.hu (by decide) Hd183.hy r183_0)
theorem d183 : ∀ l ∈ ([([29, 29, 29, 27, 29, 29, 27, 22, 3, 29, 29, 29, 27, 29, 29, 29, 26], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := deads (by decide) (closed_of Hd183 G183 L183) R183 hT
theorem Hd211 : Head 136 71 1 true p211 PR211 1090 1082 0 U211 161 1470 129002 1791 := head_ok h211
theorem G211 : ∀ r < 840, RingOK PR211 1090 1082 U211 r := rings_all (rings_cat (gapC_ok Hd211.hk Hd211.hG Hd211.hU (by decide) g211_0) (rings_cat (gapC_ok Hd211.hk Hd211.hG Hd211.hU (by decide) g211_183) (rings_cat (gapC_ok Hd211.hk Hd211.hG Hd211.hU (by decide) g211_393) (gapC_ok Hd211.hk Hd211.hG Hd211.hU (by decide) g211_540))))
theorem L211 : Good NB (ruleL PR211 1090 1082 71) ⟨U211,0,1082-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd211.hk Hd211.hG (by decide) (by decide) Hd211.hU (by decide) (by decide +kernel) (fa_cons l211_0 fa_nil)
theorem R211 : ∀ t ∈ ([([29], 4294967295), ([], 3758096383)] : List (List Nat × Nat)), RightOn 71 360 PR211 1090 1082 U211 161 1791 1470 t.1 t.2 := (fa_cat (rights_ok Hd211.hk Hd211.hG (by decide) (by decide) Hd211.hU Hd211.hu (by decide) Hd211.hy r211_0) (rights_ok Hd211.hk Hd211.hG (by decide) (by decide) Hd211.hU Hd211.hu (by decide) Hd211.hy r211_1))
theorem d211 : ∀ l ∈ ([([29, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 23, 20, 29, 29, 29], 4294967295), ([29, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 23, 20, 29, 29], 3758096383)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := deads (by decide) (closed_of Hd211 G211 L211) R211 hT
theorem Hd239 : Head 136 71 1 true p239 PR239 1150 1123 0 U239 190 986 133762 1912 := head_ok h239
theorem G239 : ∀ r < 840, RingOK PR239 1150 1123 U239 r := rings_all (rings_cat (gapC_ok Hd239.hk Hd239.hG Hd239.hU (by decide) g239_0) (rings_cat (gapC_ok Hd239.hk Hd239.hG Hd239.hU (by decide) g239_195) (rings_cat (gapC_ok Hd239.hk Hd239.hG Hd239.hU (by decide) g239_362) (gapC_ok Hd239.hk Hd239.hG Hd239.hU (by decide) g239_534))))
theorem L239 : Good NB (ruleL PR239 1150 1123 71) ⟨U239,0,1123-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd239.hk Hd239.hG (by decide) (by decide) Hd239.hU (by decide) (by decide +kernel) (fa_cons l239_0 fa_nil)
theorem R239 : ∀ t ∈ ([([], 3758096383), ([29], 4294967295)] : List (List Nat × Nat)), RightOn 71 360 PR239 1150 1123 U239 190 1912 986 t.1 t.2 := (fa_cat (rights_ok Hd239.hk Hd239.hG (by decide) (by decide) Hd239.hU Hd239.hu (by decide) Hd239.hy r239_0) (rights_ok Hd239.hk Hd239.hG (by decide) (by decide) Hd239.hU Hd239.hu (by decide) Hd239.hy r239_1))
theorem d239 : ∀ l ∈ ([([29, 29, 29, 27, 29, 29, 27, 29, 29, 29, 25, 29, 29, 29, 27, 29, 29], 3758096383), ([29, 29, 29, 27, 29, 29, 27, 29, 29, 29, 25, 29, 29, 29, 27, 29, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := deads (by decide) (closed_of Hd239 G239 L239) R239 hT
theorem d267 : ∀ l ∈ ([([29, 29, 29, 27, 29, 29, 26, 23, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := small_ok (by decide) (by decide) s267 hT
theorem d295 : ∀ l ∈ ([([29, 29, 29, 27, 27, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 29, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := small_ok (by decide) (by decide) s295 hT
theorem Hd323 : Head 136 71 1 true p323 PR323 1150 1052 6 U323 140 206 134386 2373 := head_ok h323
theorem G323 : ∀ r < 840, RingOK PR323 1150 1052 U323 r := rings_all (rings_cat (gapC_ok Hd323.hk Hd323.hG Hd323.hU (by decide) g323_0) (gapC_ok Hd323.hk Hd323.hG Hd323.hU (by decide) g323_566))
theorem L323 : Good NB (ruleL PR323 1150 1052 71) ⟨U323,0,1052-6,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd323.hk Hd323.hG (by decide) (by decide) Hd323.hU (by decide) (by decide +kernel) (fa_cons l323_0 fa_nil)
theorem R323 : ∀ t ∈ ([([], 4294967295)] : List (List Nat × Nat)), RightOn 71 360 PR323 1150 1052 U323 140 2373 206 t.1 t.2 := (rights_ok Hd323.hk Hd323.hG (by decide) (by decide) Hd323.hU Hd323.hu (by decide) Hd323.hy r323_0)
theorem d323 : ∀ l ∈ ([([29, 29, 29, 26, 29, 29, 27, 29, 29, 29, 26, 29, 29, 27, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := deads (by decide) (closed_of Hd323 G323 L323) R323 hT
theorem d351 : ∀ l ∈ ([([29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 22, 3, 29, 29, 29, 27, 29, 26, 29, 29, 27, 29, 29, 29, 27, 29, 29, 26, 29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 29, 29, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := small_ok (by decide) (by decide) s351 hT
theorem Hd379 : Head 136 71 1 true p379 PR379 1150 1077 0 U379 140 804 134760 2018 := head_ok h379
theorem G379 : ∀ r < 840, RingOK PR379 1150 1077 U379 r := rings_all (rings_cat (gapC_ok Hd379.hk Hd379.hG Hd379.hU (by decide) g379_0) (gapC_ok Hd379.hk Hd379.hG Hd379.hU (by decide) g379_649))
theorem L379 : Good NB (ruleL PR379 1150 1077 71) ⟨U379,0,1077-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd379.hk Hd379.hG (by decide) (by decide) Hd379.hU (by decide) (by decide +kernel) (fa_cons l379_0 fa_nil)
theorem R379 : ∀ t ∈ ([([], 4294967295)] : List (List Nat × Nat)), RightOn 71 360 PR379 1150 1077 U379 140 2018 804 t.1 t.2 := (rights_ok Hd379.hk Hd379.hG (by decide) (by decide) Hd379.hU Hd379.hu (by decide) Hd379.hy r379_0)
theorem d379 : ∀ l ∈ ([([29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 26, 5, 29, 20, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := deads (by decide) (closed_of Hd379 G379 L379) R379 hT
theorem Hd407 : Head 136 71 1 true p407 PR407 1150 941 0 U407 111 3036 136623 2319 := head_ok h407
theorem G407 : ∀ r < 840, RingOK PR407 1150 941 U407 r := rings_all (gapC_ok Hd407.hk Hd407.hG Hd407.hU (by decide) g407_0)
theorem L407 : Good NB (ruleL PR407 1150 941 71) ⟨U407,0,941-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd407.hk Hd407.hG (by decide) (by decide) Hd407.hU (by decide) (by decide +kernel) (fa_cons l407_0 fa_nil)
theorem R407 : ∀ t ∈ ([([], 4294967295)] : List (List Nat × Nat)), RightOn 71 360 PR407 1150 941 U407 111 2319 3036 t.1 t.2 := (rights_ok Hd407.hk Hd407.hG (by decide) (by decide) Hd407.hU Hd407.hu (by decide) Hd407.hy r407_0)
theorem d407 : ∀ l ∈ ([([29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 23, 20, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := deads (by decide) (closed_of Hd407 G407 L407) R407 hT
theorem Hd435 : Head 136 71 1 true p435 PR435 1150 1083 0 U435 111 726 136386 2698 := head_ok h435
theorem G435 : ∀ r < 840, RingOK PR435 1150 1083 U435 r := rings_all (rings_cat (gapC_ok Hd435.hk Hd435.hG Hd435.hU (by decide) g435_0) (gapC_ok Hd435.hk Hd435.hG Hd435.hU (by decide) g435_410))
theorem L435 : Good NB (ruleL PR435 1150 1083 71) ⟨U435,0,1083-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd435.hk Hd435.hG (by decide) (by decide) Hd435.hU (by decide) (by decide +kernel) (fa_cons l435_0 fa_nil)
theorem R435 : ∀ t ∈ ([([], 4294967295)] : List (List Nat × Nat)), RightOn 71 360 PR435 1150 1083 U435 111 2698 726 t.1 t.2 := (rights_ok Hd435.hk Hd435.hG (by decide) (by decide) Hd435.hU Hd435.hu (by decide) Hd435.hy r435_0)
theorem d435 : ∀ l ∈ ([([29, 29, 27, 29, 29, 29, 27, 29, 26, 29, 29, 27, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := deads (by decide) (closed_of Hd435 G435 L435) R435 hT
theorem d463 : ∀ l ∈ ([([29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 23, 8, 29, 29, 29, 27, 29, 29, 27, 29, 29, 26, 29, 29, 29, 27, 29, 29, 29, 27, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := small_ok (by decide) (by decide) s463 hT
theorem Hd491 : Head 136 71 1 true p491 PR491 1150 1001 0 U491 219 1806 131580 1672 := head_ok h491
theorem G491 : ∀ r < 840, RingOK PR491 1150 1001 U491 r := rings_all (rings_cat (gapC_ok Hd491.hk Hd491.hG Hd491.hU (by decide) g491_0) (gapC_ok Hd491.hk Hd491.hG Hd491.hU (by decide) g491_598))
theorem L491 : Good NB (ruleL PR491 1150 1001 71) ⟨U491,0,1001-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd491.hk Hd491.hG (by decide) (by decide) Hd491.hU (by decide) (by decide +kernel) (fa_cons l491_0 fa_nil)
theorem R491 : ∀ t ∈ ([([], 4294967295)] : List (List Nat × Nat)), RightOn 71 360 PR491 1150 1001 U491 219 1672 1806 t.1 t.2 := (rights_ok Hd491.hk Hd491.hG (by decide) (by decide) Hd491.hU Hd491.hu (by decide) Hd491.hy r491_0)
theorem d491 : ∀ l ∈ ([([29, 29, 27, 29, 29, 27, 29, 29, 26, 29, 29, 29, 27, 29, 29, 29, 27, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := deads (by decide) (closed_of Hd491 G491 L491) R491 hT
theorem Hd519 : Head 136 71 1 true p519 PR519 1150 1075 0 U519 111 3206 136581 2495 := head_ok h519
theorem G519 : ∀ r < 840, RingOK PR519 1150 1075 U519 r := rings_all (rings_cat (gapC_ok Hd519.hk Hd519.hG Hd519.hU (by decide) g519_0) (gapC_ok Hd519.hk Hd519.hG Hd519.hU (by decide) g519_681))
theorem L519 : Good NB (ruleL PR519 1150 1075 71) ⟨U519,0,1075-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd519.hk Hd519.hG (by decide) (by decide) Hd519.hU (by decide) (by decide +kernel) (fa_cons l519_0 fa_nil)
theorem R519 : ∀ t ∈ ([([], 4294967295)] : List (List Nat × Nat)), RightOn 71 360 PR519 1150 1075 U519 111 2495 3206 t.1 t.2 := (rights_ok Hd519.hk Hd519.hG (by decide) (by decide) Hd519.hU Hd519.hu (by decide) Hd519.hy r519_0)
theorem d519 : ∀ l ∈ ([([29, 27, 29, 29, 29, 27, 29, 29, 29, 26, 23, 21, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := deads (by decide) (closed_of Hd519 G519 L519) R519 hT
theorem Hd547 : Head 136 71 1 true p547 PR547 1150 1008 0 U547 111 3890 135706 3303 := head_ok h547
theorem G547 : ∀ r < 840, RingOK PR547 1150 1008 U547 r := rings_all (gapC_ok Hd547.hk Hd547.hG Hd547.hU (by decide) g547_0)
theorem L547 : Good NB (ruleL PR547 1150 1008 71) ⟨U547,0,1008-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd547.hk Hd547.hG (by decide) (by decide) Hd547.hU (by decide) (by decide +kernel) (fa_cons l547_0 fa_nil)
theorem R547 : ∀ t ∈ ([([], 3758096383)] : List (List Nat × Nat)), RightOn 71 360 PR547 1150 1008 U547 111 3303 3890 t.1 t.2 := (rights_ok Hd547.hk Hd547.hG (by decide) (by decide) Hd547.hU Hd547.hu (by decide) Hd547.hy r547_0)
theorem d547 : ∀ l ∈ ([([29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 26, 29], 3758096383)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := deads (by decide) (closed_of Hd547 G547 L547) R547 hT
theorem d575 : ∀ l ∈ ([([29, 29, 29, 27, 21, 29, 29, 29, 26, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := small_ok (by decide) (by decide) s575 hT
theorem Hd603 : Head 136 71 1 true p603 PR603 1066 952 0 U603 161 667 125981 1826 := head_ok h603
theorem G603 : ∀ r < 840, RingOK PR603 1066 952 U603 r := rings_all (rings_cat (gapC_ok Hd603.hk Hd603.hG Hd603.hU (by decide) g603_0) (gapC_ok Hd603.hk Hd603.hG Hd603.hU (by decide) g603_750))
theorem L603 : Good NB (ruleL PR603 1066 952 71) ⟨U603,0,952-0,0⟩ := left_ok (B := 0) (ps := [([], 2147483647)]) Hd603.hk Hd603.hG (by decide) (by decide) Hd603.hU (by decide) (by decide +kernel) (fa_cons l603_0 fa_nil)
theorem R603 : ∀ t ∈ ([([], 4294967295)] : List (List Nat × Nat)), RightOn 71 360 PR603 1066 952 U603 161 1826 667 t.1 t.2 := (rights_ok Hd603.hk Hd603.hG (by decide) (by decide) Hd603.hU Hd603.hu (by decide) Hd603.hy r603_0)
theorem d603 : ∀ l ∈ ([([29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 29, 20, 29, 29], 4294967295)] : List (List Nat × Nat)), DeadM 136 71 (fun k => 1 ≤ k) l := deads (by decide) (closed_of Hd603 G603 L603) R603 hT
theorem d631 : ∀ l ∈ [([29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 28],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s631 _ hT)
theorem d659 : ∀ l ∈ [([29, 29, 27, 29, 29, 29, 27, 21, 29, 29, 29, 26, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 29, 29, 26, 29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 27, 29, 29, 29, 27, 29, 29, 27],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s659 _ hT)
theorem d687 : ∀ l ∈ [([29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 10, 29, 8, 29, 29, 27],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s687 _ hT)
theorem d715 : ∀ l ∈ [([29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 23, 8, 29, 29, 29, 27, 29, 26, 29, 29, 27, 29, 29, 29, 27, 29, 29, 26, 29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 10],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s715 _ hT)
theorem d743 : ∀ l ∈ [([29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 19, 29, 29, 29, 27, 29, 29, 29, 27, 29],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s743 _ hT)
theorem d771 : ∀ l ∈ [([29, 29, 29, 27, 29, 29, 27, 21, 29, 29, 29, 27, 29, 29, 29, 27, 28],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s771 _ hT)
theorem d799 : ∀ l ∈ [([29, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 8, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 22],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s799 _ hT)
theorem d827 : ∀ l ∈ [([29, 29, 29, 27, 29, 29, 29, 26, 5, 27, 29, 29, 27, 29, 29, 29, 27, 10],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s827 _ hT)
theorem d855 : ∀ l ∈ [([29, 29, 29, 27, 29, 29, 29, 27, 21, 29, 29, 29, 27, 23, 26, 29, 29, 29, 26, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 29, 29, 26, 29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 27, 29, 29, 29, 27, 29, 29, 27],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s855 _ hT)
theorem d883 : ∀ l ∈ [([29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 25, 5, 29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 26, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 22],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s883 _ hT)
theorem d911 : ∀ l ∈ [([29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 25, 5, 29, 27, 29, 29, 29],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s911 _ hT)
theorem d939 : ∀ l ∈ [([29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 26, 10, 29, 27, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 26, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 27, 29, 29, 29, 27, 29, 29, 29, 26, 23, 21, 29, 29, 29, 27, 21, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 23],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s939 _ hT)
theorem d967 : ∀ l ∈ [([29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 26, 29, 28, 3, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 26, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 27, 29, 29, 29, 27, 29, 29, 29, 26, 10],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s967 _ hT)
theorem d995 : ∀ l ∈ [([29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 26, 29, 29, 8, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 25],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s995 _ hT)
theorem d1023 : ∀ l ∈ [([29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 26, 29, 29, 8, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 26, 29, 29, 27, 29, 29, 27, 29, 29, 29, 27, 27, 29, 29, 29, 27, 29, 29, 29, 27],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s1023 _ hT)
theorem d1051 : ∀ l ∈ [([29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 27, 28, 3, 29, 29, 27],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s1051 _ hT)
theorem d1079 : ∀ l ∈ [([29, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 29, 7, 29, 29, 27, 29, 29, 29, 27, 29, 29, 29, 27, 29, 26],4294967295)], DeadM 136 71 (fun k => 1 ≤ k) l := dead_one (deadC_ok (by decide) (by decide) s1079 _ hT)
theorem jn15 : ∀ l ∈ lv15, DeadM 136 71 (fun k => 1 ≤ k) l := (fa_cat d15 (fa_cat d43 (fa_cat d71 (fa_cat d99 (fa_cat d127 (fa_cat d155 (fa_cat d183 (fa_cat d211 (fa_cat d239 (fa_cat d267 (fa_cat d295 (fa_cat d323 (fa_cat d351 (fa_cat d379 (fa_cat d407 (fa_cat d435 (fa_cat d463 (fa_cat d491 (fa_cat d519 (fa_cat d547 (fa_cat d575 (fa_cat d603 (fa_cat d631 (fa_cat d659 (fa_cat d687 (fa_cat d715 (fa_cat d743 (fa_cat d771 (fa_cat d799 (fa_cat d827 (fa_cat d855 (fa_cat d883 (fa_cat d911 (fa_cat d939 (fa_cat d967 (fa_cat d995 (fa_cat d1023 (fa_cat d1051 d1079))))))))))))))))))))))))))))))))))))))
end N7
