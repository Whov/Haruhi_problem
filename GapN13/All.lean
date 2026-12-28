import GapN13.Chk0
import GapN13.Chk1
import GapN13.Chk2
import GapN13.Chk3
import GapN13.Chk4
import GapN13.Chk5
import GapN13.Chk6
import GapN13.Chk7
import GapN13.Chk8
import GapN13.Chk9
import GapN13.Chk10
import GapN13.Chk11
import GapN13.Chk12
import GapN13.Chk13
import GapN13.Chk14
import GapN13.Chk15
import GapN13.Chk16
import GapN13.Chk17
import GapN13.Chk18
import GapN13.Chk19
import GapN13.Chk20
import GapN13.Chk21
import GapN13.Chk22
import GapN13.Chk23
import GapN13.Chk24
import GapN13.Chk25
import GapN13.Chk26
import GapN13.Chk27
import GapN13.Chk28
import GapN13.Own0
import GapN13.Own1
import GapN13.Own2
import GapN13.Own3
import GapN13.Own4
import GapN13.Own5
import GapN13.Own6
import GapN13.Own7
import GapN13.Own8
import GapN13.Own9
import GapN13.Own10
import GapN13.Own11
import GapN13.Own12
import GapN13.Own13
import GapN13.Own14
import GapN13.Own15
import GapN13.Own16

/-! Generated. All facts of the certificate. -/

namespace SuperpermLowerBounds.Tropic.GapA.GapN13

theorem words_ok : ∀ i < 3587, ∃ l, wordB params dat i l = true := by
  intro i h
  rcases Nat.lt_or_ge i 1792 with h0_225 | h0_225
  · rcases Nat.lt_or_ge i 896 with h0_112 | h0_112
    · rcases Nat.lt_or_ge i 448 with h0_56 | h0_56
      · rcases Nat.lt_or_ge i 224 with h0_28 | h0_28
        · rcases Nat.lt_or_ge i 112 with h0_14 | h0_14
          · rcases Nat.lt_or_ge i 48 with h0_7 | h0_7
            · rcases Nat.lt_or_ge i 16 with h0_3 | h0_3
              · exact w0 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 32 with h1_3 | h1_3
                · exact w1 i (by omega) (by omega)
                · exact w2 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 80 with h3_7 | h3_7
              · rcases Nat.lt_or_ge i 64 with h3_5 | h3_5
                · exact w3 i (by omega) (by omega)
                · exact w4 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 96 with h5_7 | h5_7
                · exact w5 i (by omega) (by omega)
                · exact w6 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 160 with h7_14 | h7_14
            · rcases Nat.lt_or_ge i 128 with h7_10 | h7_10
              · exact w7 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 144 with h8_10 | h8_10
                · exact w8 i (by omega) (by omega)
                · exact w9 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 192 with h10_14 | h10_14
              · rcases Nat.lt_or_ge i 176 with h10_12 | h10_12
                · exact w10 i (by omega) (by omega)
                · exact w11 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 208 with h12_14 | h12_14
                · exact w12 i (by omega) (by omega)
                · exact w13 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 336 with h14_28 | h14_28
          · rcases Nat.lt_or_ge i 272 with h14_21 | h14_21
            · rcases Nat.lt_or_ge i 240 with h14_17 | h14_17
              · exact w14 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 256 with h15_17 | h15_17
                · exact w15 i (by omega) (by omega)
                · exact w16 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 304 with h17_21 | h17_21
              · rcases Nat.lt_or_ge i 288 with h17_19 | h17_19
                · exact w17 i (by omega) (by omega)
                · exact w18 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 320 with h19_21 | h19_21
                · exact w19 i (by omega) (by omega)
                · exact w20 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 384 with h21_28 | h21_28
            · rcases Nat.lt_or_ge i 352 with h21_24 | h21_24
              · exact w21 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 368 with h22_24 | h22_24
                · exact w22 i (by omega) (by omega)
                · exact w23 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 416 with h24_28 | h24_28
              · rcases Nat.lt_or_ge i 400 with h24_26 | h24_26
                · exact w24 i (by omega) (by omega)
                · exact w25 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 432 with h26_28 | h26_28
                · exact w26 i (by omega) (by omega)
                · exact w27 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 672 with h28_56 | h28_56
        · rcases Nat.lt_or_ge i 560 with h28_42 | h28_42
          · rcases Nat.lt_or_ge i 496 with h28_35 | h28_35
            · rcases Nat.lt_or_ge i 464 with h28_31 | h28_31
              · exact w28 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 480 with h29_31 | h29_31
                · exact w29 i (by omega) (by omega)
                · exact w30 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 528 with h31_35 | h31_35
              · rcases Nat.lt_or_ge i 512 with h31_33 | h31_33
                · exact w31 i (by omega) (by omega)
                · exact w32 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 544 with h33_35 | h33_35
                · exact w33 i (by omega) (by omega)
                · exact w34 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 608 with h35_42 | h35_42
            · rcases Nat.lt_or_ge i 576 with h35_38 | h35_38
              · exact w35 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 592 with h36_38 | h36_38
                · exact w36 i (by omega) (by omega)
                · exact w37 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 640 with h38_42 | h38_42
              · rcases Nat.lt_or_ge i 624 with h38_40 | h38_40
                · exact w38 i (by omega) (by omega)
                · exact w39 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 656 with h40_42 | h40_42
                · exact w40 i (by omega) (by omega)
                · exact w41 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 784 with h42_56 | h42_56
          · rcases Nat.lt_or_ge i 720 with h42_49 | h42_49
            · rcases Nat.lt_or_ge i 688 with h42_45 | h42_45
              · exact w42 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 704 with h43_45 | h43_45
                · exact w43 i (by omega) (by omega)
                · exact w44 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 752 with h45_49 | h45_49
              · rcases Nat.lt_or_ge i 736 with h45_47 | h45_47
                · exact w45 i (by omega) (by omega)
                · exact w46 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 768 with h47_49 | h47_49
                · exact w47 i (by omega) (by omega)
                · exact w48 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 832 with h49_56 | h49_56
            · rcases Nat.lt_or_ge i 800 with h49_52 | h49_52
              · exact w49 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 816 with h50_52 | h50_52
                · exact w50 i (by omega) (by omega)
                · exact w51 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 864 with h52_56 | h52_56
              · rcases Nat.lt_or_ge i 848 with h52_54 | h52_54
                · exact w52 i (by omega) (by omega)
                · exact w53 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 880 with h54_56 | h54_56
                · exact w54 i (by omega) (by omega)
                · exact w55 i (by omega) (by omega)
    · rcases Nat.lt_or_ge i 1344 with h56_112 | h56_112
      · rcases Nat.lt_or_ge i 1120 with h56_84 | h56_84
        · rcases Nat.lt_or_ge i 1008 with h56_70 | h56_70
          · rcases Nat.lt_or_ge i 944 with h56_63 | h56_63
            · rcases Nat.lt_or_ge i 912 with h56_59 | h56_59
              · exact w56 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 928 with h57_59 | h57_59
                · exact w57 i (by omega) (by omega)
                · exact w58 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 976 with h59_63 | h59_63
              · rcases Nat.lt_or_ge i 960 with h59_61 | h59_61
                · exact w59 i (by omega) (by omega)
                · exact w60 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 992 with h61_63 | h61_63
                · exact w61 i (by omega) (by omega)
                · exact w62 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 1056 with h63_70 | h63_70
            · rcases Nat.lt_or_ge i 1024 with h63_66 | h63_66
              · exact w63 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1040 with h64_66 | h64_66
                · exact w64 i (by omega) (by omega)
                · exact w65 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1088 with h66_70 | h66_70
              · rcases Nat.lt_or_ge i 1072 with h66_68 | h66_68
                · exact w66 i (by omega) (by omega)
                · exact w67 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1104 with h68_70 | h68_70
                · exact w68 i (by omega) (by omega)
                · exact w69 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 1232 with h70_84 | h70_84
          · rcases Nat.lt_or_ge i 1168 with h70_77 | h70_77
            · rcases Nat.lt_or_ge i 1136 with h70_73 | h70_73
              · exact w70 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1152 with h71_73 | h71_73
                · exact w71 i (by omega) (by omega)
                · exact w72 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1200 with h73_77 | h73_77
              · rcases Nat.lt_or_ge i 1184 with h73_75 | h73_75
                · exact w73 i (by omega) (by omega)
                · exact w74 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1216 with h75_77 | h75_77
                · exact w75 i (by omega) (by omega)
                · exact w76 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 1280 with h77_84 | h77_84
            · rcases Nat.lt_or_ge i 1248 with h77_80 | h77_80
              · exact w77 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1264 with h78_80 | h78_80
                · exact w78 i (by omega) (by omega)
                · exact w79 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1312 with h80_84 | h80_84
              · rcases Nat.lt_or_ge i 1296 with h80_82 | h80_82
                · exact w80 i (by omega) (by omega)
                · exact w81 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1328 with h82_84 | h82_84
                · exact w82 i (by omega) (by omega)
                · exact w83 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 1568 with h84_112 | h84_112
        · rcases Nat.lt_or_ge i 1456 with h84_98 | h84_98
          · rcases Nat.lt_or_ge i 1392 with h84_91 | h84_91
            · rcases Nat.lt_or_ge i 1360 with h84_87 | h84_87
              · exact w84 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1376 with h85_87 | h85_87
                · exact w85 i (by omega) (by omega)
                · exact w86 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1424 with h87_91 | h87_91
              · rcases Nat.lt_or_ge i 1408 with h87_89 | h87_89
                · exact w87 i (by omega) (by omega)
                · exact w88 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1440 with h89_91 | h89_91
                · exact w89 i (by omega) (by omega)
                · exact w90 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 1504 with h91_98 | h91_98
            · rcases Nat.lt_or_ge i 1472 with h91_94 | h91_94
              · exact w91 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1488 with h92_94 | h92_94
                · exact w92 i (by omega) (by omega)
                · exact w93 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1536 with h94_98 | h94_98
              · rcases Nat.lt_or_ge i 1520 with h94_96 | h94_96
                · exact w94 i (by omega) (by omega)
                · exact w95 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1552 with h96_98 | h96_98
                · exact w96 i (by omega) (by omega)
                · exact w97 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 1680 with h98_112 | h98_112
          · rcases Nat.lt_or_ge i 1616 with h98_105 | h98_105
            · rcases Nat.lt_or_ge i 1584 with h98_101 | h98_101
              · exact w98 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1600 with h99_101 | h99_101
                · exact w99 i (by omega) (by omega)
                · exact w100 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1648 with h101_105 | h101_105
              · rcases Nat.lt_or_ge i 1632 with h101_103 | h101_103
                · exact w101 i (by omega) (by omega)
                · exact w102 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1664 with h103_105 | h103_105
                · exact w103 i (by omega) (by omega)
                · exact w104 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 1728 with h105_112 | h105_112
            · rcases Nat.lt_or_ge i 1696 with h105_108 | h105_108
              · exact w105 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1712 with h106_108 | h106_108
                · exact w106 i (by omega) (by omega)
                · exact w107 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1760 with h108_112 | h108_112
              · rcases Nat.lt_or_ge i 1744 with h108_110 | h108_110
                · exact w108 i (by omega) (by omega)
                · exact w109 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1776 with h110_112 | h110_112
                · exact w110 i (by omega) (by omega)
                · exact w111 i (by omega) (by omega)
  · rcases Nat.lt_or_ge i 2688 with h112_225 | h112_225
    · rcases Nat.lt_or_ge i 2240 with h112_168 | h112_168
      · rcases Nat.lt_or_ge i 2016 with h112_140 | h112_140
        · rcases Nat.lt_or_ge i 1904 with h112_126 | h112_126
          · rcases Nat.lt_or_ge i 1840 with h112_119 | h112_119
            · rcases Nat.lt_or_ge i 1808 with h112_115 | h112_115
              · exact w112 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1824 with h113_115 | h113_115
                · exact w113 i (by omega) (by omega)
                · exact w114 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1872 with h115_119 | h115_119
              · rcases Nat.lt_or_ge i 1856 with h115_117 | h115_117
                · exact w115 i (by omega) (by omega)
                · exact w116 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1888 with h117_119 | h117_119
                · exact w117 i (by omega) (by omega)
                · exact w118 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 1952 with h119_126 | h119_126
            · rcases Nat.lt_or_ge i 1920 with h119_122 | h119_122
              · exact w119 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 1936 with h120_122 | h120_122
                · exact w120 i (by omega) (by omega)
                · exact w121 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1984 with h122_126 | h122_126
              · rcases Nat.lt_or_ge i 1968 with h122_124 | h122_124
                · exact w122 i (by omega) (by omega)
                · exact w123 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2000 with h124_126 | h124_126
                · exact w124 i (by omega) (by omega)
                · exact w125 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 2128 with h126_140 | h126_140
          · rcases Nat.lt_or_ge i 2064 with h126_133 | h126_133
            · rcases Nat.lt_or_ge i 2032 with h126_129 | h126_129
              · exact w126 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2048 with h127_129 | h127_129
                · exact w127 i (by omega) (by omega)
                · exact w128 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2096 with h129_133 | h129_133
              · rcases Nat.lt_or_ge i 2080 with h129_131 | h129_131
                · exact w129 i (by omega) (by omega)
                · exact w130 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2112 with h131_133 | h131_133
                · exact w131 i (by omega) (by omega)
                · exact w132 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 2176 with h133_140 | h133_140
            · rcases Nat.lt_or_ge i 2144 with h133_136 | h133_136
              · exact w133 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2160 with h134_136 | h134_136
                · exact w134 i (by omega) (by omega)
                · exact w135 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2208 with h136_140 | h136_140
              · rcases Nat.lt_or_ge i 2192 with h136_138 | h136_138
                · exact w136 i (by omega) (by omega)
                · exact w137 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2224 with h138_140 | h138_140
                · exact w138 i (by omega) (by omega)
                · exact w139 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 2464 with h140_168 | h140_168
        · rcases Nat.lt_or_ge i 2352 with h140_154 | h140_154
          · rcases Nat.lt_or_ge i 2288 with h140_147 | h140_147
            · rcases Nat.lt_or_ge i 2256 with h140_143 | h140_143
              · exact w140 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2272 with h141_143 | h141_143
                · exact w141 i (by omega) (by omega)
                · exact w142 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2320 with h143_147 | h143_147
              · rcases Nat.lt_or_ge i 2304 with h143_145 | h143_145
                · exact w143 i (by omega) (by omega)
                · exact w144 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2336 with h145_147 | h145_147
                · exact w145 i (by omega) (by omega)
                · exact w146 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 2400 with h147_154 | h147_154
            · rcases Nat.lt_or_ge i 2368 with h147_150 | h147_150
              · exact w147 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2384 with h148_150 | h148_150
                · exact w148 i (by omega) (by omega)
                · exact w149 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2432 with h150_154 | h150_154
              · rcases Nat.lt_or_ge i 2416 with h150_152 | h150_152
                · exact w150 i (by omega) (by omega)
                · exact w151 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2448 with h152_154 | h152_154
                · exact w152 i (by omega) (by omega)
                · exact w153 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 2576 with h154_168 | h154_168
          · rcases Nat.lt_or_ge i 2512 with h154_161 | h154_161
            · rcases Nat.lt_or_ge i 2480 with h154_157 | h154_157
              · exact w154 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2496 with h155_157 | h155_157
                · exact w155 i (by omega) (by omega)
                · exact w156 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2544 with h157_161 | h157_161
              · rcases Nat.lt_or_ge i 2528 with h157_159 | h157_159
                · exact w157 i (by omega) (by omega)
                · exact w158 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2560 with h159_161 | h159_161
                · exact w159 i (by omega) (by omega)
                · exact w160 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 2624 with h161_168 | h161_168
            · rcases Nat.lt_or_ge i 2592 with h161_164 | h161_164
              · exact w161 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2608 with h162_164 | h162_164
                · exact w162 i (by omega) (by omega)
                · exact w163 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2656 with h164_168 | h164_168
              · rcases Nat.lt_or_ge i 2640 with h164_166 | h164_166
                · exact w164 i (by omega) (by omega)
                · exact w165 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2672 with h166_168 | h166_168
                · exact w166 i (by omega) (by omega)
                · exact w167 i (by omega) (by omega)
    · rcases Nat.lt_or_ge i 3136 with h168_225 | h168_225
      · rcases Nat.lt_or_ge i 2912 with h168_196 | h168_196
        · rcases Nat.lt_or_ge i 2800 with h168_182 | h168_182
          · rcases Nat.lt_or_ge i 2736 with h168_175 | h168_175
            · rcases Nat.lt_or_ge i 2704 with h168_171 | h168_171
              · exact w168 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2720 with h169_171 | h169_171
                · exact w169 i (by omega) (by omega)
                · exact w170 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2768 with h171_175 | h171_175
              · rcases Nat.lt_or_ge i 2752 with h171_173 | h171_173
                · exact w171 i (by omega) (by omega)
                · exact w172 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2784 with h173_175 | h173_175
                · exact w173 i (by omega) (by omega)
                · exact w174 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 2848 with h175_182 | h175_182
            · rcases Nat.lt_or_ge i 2816 with h175_178 | h175_178
              · exact w175 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2832 with h176_178 | h176_178
                · exact w176 i (by omega) (by omega)
                · exact w177 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2880 with h178_182 | h178_182
              · rcases Nat.lt_or_ge i 2864 with h178_180 | h178_180
                · exact w178 i (by omega) (by omega)
                · exact w179 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2896 with h180_182 | h180_182
                · exact w180 i (by omega) (by omega)
                · exact w181 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 3024 with h182_196 | h182_196
          · rcases Nat.lt_or_ge i 2960 with h182_189 | h182_189
            · rcases Nat.lt_or_ge i 2928 with h182_185 | h182_185
              · exact w182 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 2944 with h183_185 | h183_185
                · exact w183 i (by omega) (by omega)
                · exact w184 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2992 with h185_189 | h185_189
              · rcases Nat.lt_or_ge i 2976 with h185_187 | h185_187
                · exact w185 i (by omega) (by omega)
                · exact w186 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 3008 with h187_189 | h187_189
                · exact w187 i (by omega) (by omega)
                · exact w188 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 3072 with h189_196 | h189_196
            · rcases Nat.lt_or_ge i 3040 with h189_192 | h189_192
              · exact w189 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 3056 with h190_192 | h190_192
                · exact w190 i (by omega) (by omega)
                · exact w191 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 3104 with h192_196 | h192_196
              · rcases Nat.lt_or_ge i 3088 with h192_194 | h192_194
                · exact w192 i (by omega) (by omega)
                · exact w193 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 3120 with h194_196 | h194_196
                · exact w194 i (by omega) (by omega)
                · exact w195 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 3360 with h196_225 | h196_225
        · rcases Nat.lt_or_ge i 3248 with h196_210 | h196_210
          · rcases Nat.lt_or_ge i 3184 with h196_203 | h196_203
            · rcases Nat.lt_or_ge i 3152 with h196_199 | h196_199
              · exact w196 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 3168 with h197_199 | h197_199
                · exact w197 i (by omega) (by omega)
                · exact w198 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 3216 with h199_203 | h199_203
              · rcases Nat.lt_or_ge i 3200 with h199_201 | h199_201
                · exact w199 i (by omega) (by omega)
                · exact w200 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 3232 with h201_203 | h201_203
                · exact w201 i (by omega) (by omega)
                · exact w202 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 3296 with h203_210 | h203_210
            · rcases Nat.lt_or_ge i 3264 with h203_206 | h203_206
              · exact w203 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 3280 with h204_206 | h204_206
                · exact w204 i (by omega) (by omega)
                · exact w205 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 3328 with h206_210 | h206_210
              · rcases Nat.lt_or_ge i 3312 with h206_208 | h206_208
                · exact w206 i (by omega) (by omega)
                · exact w207 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 3344 with h208_210 | h208_210
                · exact w208 i (by omega) (by omega)
                · exact w209 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 3472 with h210_225 | h210_225
          · rcases Nat.lt_or_ge i 3408 with h210_217 | h210_217
            · rcases Nat.lt_or_ge i 3376 with h210_213 | h210_213
              · exact w210 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 3392 with h211_213 | h211_213
                · exact w211 i (by omega) (by omega)
                · exact w212 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 3440 with h213_217 | h213_217
              · rcases Nat.lt_or_ge i 3424 with h213_215 | h213_215
                · exact w213 i (by omega) (by omega)
                · exact w214 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 3456 with h215_217 | h215_217
                · exact w215 i (by omega) (by omega)
                · exact w216 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 3536 with h217_225 | h217_225
            · rcases Nat.lt_or_ge i 3504 with h217_221 | h217_221
              · rcases Nat.lt_or_ge i 3488 with h217_219 | h217_219
                · exact w217 i (by omega) (by omega)
                · exact w218 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 3520 with h219_221 | h219_221
                · exact w219 i (by omega) (by omega)
                · exact w220 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 3568 with h221_225 | h221_225
              · rcases Nat.lt_or_ge i 3552 with h221_223 | h221_223
                · exact w221 i (by omega) (by omega)
                · exact w222 i (by omega) (by omega)
              · rcases Nat.lt_or_ge i 3584 with h223_225 | h223_225
                · exact w223 i (by omega) (by omega)
                · exact w224 i (by omega) (by omega)

theorem own_ok : ∀ i < 3587, LimOk 13 (dat.word i (dat.len i)) (dat.lim i (dat.len i)) := by
  intro i h
  rcases Nat.lt_or_ge i 1792 with h0_113 | h0_113
  · rcases Nat.lt_or_ge i 896 with h0_56 | h0_56
    · rcases Nat.lt_or_ge i 448 with h0_28 | h0_28
      · rcases Nat.lt_or_ge i 224 with h0_14 | h0_14
        · rcases Nat.lt_or_ge i 96 with h0_7 | h0_7
          · rcases Nat.lt_or_ge i 32 with h0_3 | h0_3
            · exact o0 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 64 with h1_3 | h1_3
              · exact o1 i (by omega) (by omega)
              · exact o2 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 160 with h3_7 | h3_7
            · rcases Nat.lt_or_ge i 128 with h3_5 | h3_5
              · exact o3 i (by omega) (by omega)
              · exact o4 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 192 with h5_7 | h5_7
              · exact o5 i (by omega) (by omega)
              · exact o6 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 320 with h7_14 | h7_14
          · rcases Nat.lt_or_ge i 256 with h7_10 | h7_10
            · exact o7 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 288 with h8_10 | h8_10
              · exact o8 i (by omega) (by omega)
              · exact o9 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 384 with h10_14 | h10_14
            · rcases Nat.lt_or_ge i 352 with h10_12 | h10_12
              · exact o10 i (by omega) (by omega)
              · exact o11 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 416 with h12_14 | h12_14
              · exact o12 i (by omega) (by omega)
              · exact o13 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 672 with h14_28 | h14_28
        · rcases Nat.lt_or_ge i 544 with h14_21 | h14_21
          · rcases Nat.lt_or_ge i 480 with h14_17 | h14_17
            · exact o14 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 512 with h15_17 | h15_17
              · exact o15 i (by omega) (by omega)
              · exact o16 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 608 with h17_21 | h17_21
            · rcases Nat.lt_or_ge i 576 with h17_19 | h17_19
              · exact o17 i (by omega) (by omega)
              · exact o18 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 640 with h19_21 | h19_21
              · exact o19 i (by omega) (by omega)
              · exact o20 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 768 with h21_28 | h21_28
          · rcases Nat.lt_or_ge i 704 with h21_24 | h21_24
            · exact o21 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 736 with h22_24 | h22_24
              · exact o22 i (by omega) (by omega)
              · exact o23 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 832 with h24_28 | h24_28
            · rcases Nat.lt_or_ge i 800 with h24_26 | h24_26
              · exact o24 i (by omega) (by omega)
              · exact o25 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 864 with h26_28 | h26_28
              · exact o26 i (by omega) (by omega)
              · exact o27 i (by omega) (by omega)
    · rcases Nat.lt_or_ge i 1344 with h28_56 | h28_56
      · rcases Nat.lt_or_ge i 1120 with h28_42 | h28_42
        · rcases Nat.lt_or_ge i 992 with h28_35 | h28_35
          · rcases Nat.lt_or_ge i 928 with h28_31 | h28_31
            · exact o28 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 960 with h29_31 | h29_31
              · exact o29 i (by omega) (by omega)
              · exact o30 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 1056 with h31_35 | h31_35
            · rcases Nat.lt_or_ge i 1024 with h31_33 | h31_33
              · exact o31 i (by omega) (by omega)
              · exact o32 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1088 with h33_35 | h33_35
              · exact o33 i (by omega) (by omega)
              · exact o34 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 1216 with h35_42 | h35_42
          · rcases Nat.lt_or_ge i 1152 with h35_38 | h35_38
            · exact o35 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1184 with h36_38 | h36_38
              · exact o36 i (by omega) (by omega)
              · exact o37 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 1280 with h38_42 | h38_42
            · rcases Nat.lt_or_ge i 1248 with h38_40 | h38_40
              · exact o38 i (by omega) (by omega)
              · exact o39 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1312 with h40_42 | h40_42
              · exact o40 i (by omega) (by omega)
              · exact o41 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 1568 with h42_56 | h42_56
        · rcases Nat.lt_or_ge i 1440 with h42_49 | h42_49
          · rcases Nat.lt_or_ge i 1376 with h42_45 | h42_45
            · exact o42 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1408 with h43_45 | h43_45
              · exact o43 i (by omega) (by omega)
              · exact o44 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 1504 with h45_49 | h45_49
            · rcases Nat.lt_or_ge i 1472 with h45_47 | h45_47
              · exact o45 i (by omega) (by omega)
              · exact o46 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1536 with h47_49 | h47_49
              · exact o47 i (by omega) (by omega)
              · exact o48 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 1664 with h49_56 | h49_56
          · rcases Nat.lt_or_ge i 1600 with h49_52 | h49_52
            · exact o49 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1632 with h50_52 | h50_52
              · exact o50 i (by omega) (by omega)
              · exact o51 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 1728 with h52_56 | h52_56
            · rcases Nat.lt_or_ge i 1696 with h52_54 | h52_54
              · exact o52 i (by omega) (by omega)
              · exact o53 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1760 with h54_56 | h54_56
              · exact o54 i (by omega) (by omega)
              · exact o55 i (by omega) (by omega)
  · rcases Nat.lt_or_ge i 2688 with h56_113 | h56_113
    · rcases Nat.lt_or_ge i 2240 with h56_84 | h56_84
      · rcases Nat.lt_or_ge i 2016 with h56_70 | h56_70
        · rcases Nat.lt_or_ge i 1888 with h56_63 | h56_63
          · rcases Nat.lt_or_ge i 1824 with h56_59 | h56_59
            · exact o56 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1856 with h57_59 | h57_59
              · exact o57 i (by omega) (by omega)
              · exact o58 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 1952 with h59_63 | h59_63
            · rcases Nat.lt_or_ge i 1920 with h59_61 | h59_61
              · exact o59 i (by omega) (by omega)
              · exact o60 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 1984 with h61_63 | h61_63
              · exact o61 i (by omega) (by omega)
              · exact o62 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 2112 with h63_70 | h63_70
          · rcases Nat.lt_or_ge i 2048 with h63_66 | h63_66
            · exact o63 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2080 with h64_66 | h64_66
              · exact o64 i (by omega) (by omega)
              · exact o65 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 2176 with h66_70 | h66_70
            · rcases Nat.lt_or_ge i 2144 with h66_68 | h66_68
              · exact o66 i (by omega) (by omega)
              · exact o67 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2208 with h68_70 | h68_70
              · exact o68 i (by omega) (by omega)
              · exact o69 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 2464 with h70_84 | h70_84
        · rcases Nat.lt_or_ge i 2336 with h70_77 | h70_77
          · rcases Nat.lt_or_ge i 2272 with h70_73 | h70_73
            · exact o70 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2304 with h71_73 | h71_73
              · exact o71 i (by omega) (by omega)
              · exact o72 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 2400 with h73_77 | h73_77
            · rcases Nat.lt_or_ge i 2368 with h73_75 | h73_75
              · exact o73 i (by omega) (by omega)
              · exact o74 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2432 with h75_77 | h75_77
              · exact o75 i (by omega) (by omega)
              · exact o76 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 2560 with h77_84 | h77_84
          · rcases Nat.lt_or_ge i 2496 with h77_80 | h77_80
            · exact o77 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2528 with h78_80 | h78_80
              · exact o78 i (by omega) (by omega)
              · exact o79 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 2624 with h80_84 | h80_84
            · rcases Nat.lt_or_ge i 2592 with h80_82 | h80_82
              · exact o80 i (by omega) (by omega)
              · exact o81 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2656 with h82_84 | h82_84
              · exact o82 i (by omega) (by omega)
              · exact o83 i (by omega) (by omega)
    · rcases Nat.lt_or_ge i 3136 with h84_113 | h84_113
      · rcases Nat.lt_or_ge i 2912 with h84_98 | h84_98
        · rcases Nat.lt_or_ge i 2784 with h84_91 | h84_91
          · rcases Nat.lt_or_ge i 2720 with h84_87 | h84_87
            · exact o84 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2752 with h85_87 | h85_87
              · exact o85 i (by omega) (by omega)
              · exact o86 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 2848 with h87_91 | h87_91
            · rcases Nat.lt_or_ge i 2816 with h87_89 | h87_89
              · exact o87 i (by omega) (by omega)
              · exact o88 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2880 with h89_91 | h89_91
              · exact o89 i (by omega) (by omega)
              · exact o90 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 3008 with h91_98 | h91_98
          · rcases Nat.lt_or_ge i 2944 with h91_94 | h91_94
            · exact o91 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 2976 with h92_94 | h92_94
              · exact o92 i (by omega) (by omega)
              · exact o93 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 3072 with h94_98 | h94_98
            · rcases Nat.lt_or_ge i 3040 with h94_96 | h94_96
              · exact o94 i (by omega) (by omega)
              · exact o95 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 3104 with h96_98 | h96_98
              · exact o96 i (by omega) (by omega)
              · exact o97 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 3360 with h98_113 | h98_113
        · rcases Nat.lt_or_ge i 3232 with h98_105 | h98_105
          · rcases Nat.lt_or_ge i 3168 with h98_101 | h98_101
            · exact o98 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 3200 with h99_101 | h99_101
              · exact o99 i (by omega) (by omega)
              · exact o100 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 3296 with h101_105 | h101_105
            · rcases Nat.lt_or_ge i 3264 with h101_103 | h101_103
              · exact o101 i (by omega) (by omega)
              · exact o102 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 3328 with h103_105 | h103_105
              · exact o103 i (by omega) (by omega)
              · exact o104 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 3488 with h105_113 | h105_113
          · rcases Nat.lt_or_ge i 3424 with h105_109 | h105_109
            · rcases Nat.lt_or_ge i 3392 with h105_107 | h105_107
              · exact o105 i (by omega) (by omega)
              · exact o106 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 3456 with h107_109 | h107_109
              · exact o107 i (by omega) (by omega)
              · exact o108 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 3552 with h109_113 | h109_113
            · rcases Nat.lt_or_ge i 3520 with h109_111 | h109_111
              · exact o109 i (by omega) (by omega)
              · exact o110 i (by omega) (by omega)
            · rcases Nat.lt_or_ge i 3584 with h111_113 | h111_113
              · exact o111 i (by omega) (by omega)
              · exact o112 i (by omega) (by omega)

theorem root_lim : LimOk 13 [] 80 :=
  limOk_of_clash (i1 := 0) (j1 := 9) (j2 := 9) (by norm_num) (by norm_num) (by decide +kernel)

theorem root_edge : ∀ g, Fits 13 80 g → Tgt params dat [] g (2 * 1646372) :=
  rootB_spec (p := params) (by decide) (l := [⟨7,33,1⟩,⟨6,36,1⟩]) (by decide +kernel)

theorem facts : Facts params dat :=
  facts_of (by decide) (by decide) (by decide) words_ok own_ok root_lim (by decide) (by decide) root_edge

end SuperpermLowerBounds.Tropic.GapA.GapN13
