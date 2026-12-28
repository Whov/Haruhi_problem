import GapK12.Chk0
import GapK12.Own0
import GapK12.Chk1
import GapK12.Own1
import GapK12.Chk2
import GapK12.Own2
import GapK12.Chk3
import GapK12.Own3
import GapK12.Chk4
import GapK12.Own4
import GapK12.Chk5
import GapK12.Own5
import GapK12.Chk6
import GapK12.Own6
import GapK12.Chk7
import GapK12.Own7
import GapK12.Chk8
import GapK12.Own8
import GapK12.Chk9
import GapK12.Own9
import GapK12.Chk10
import GapK12.Own10
import GapK12.Chk11
import GapK12.Own11
import GapK12.Chk12
import GapK12.Own12
import GapK12.Chk13
import GapK12.Own13
import GapK12.Chk14
import GapK12.Own14
import GapK12.Chk15
import GapK12.Own15
import GapK12.Chk16
import GapK12.Own16
import GapK12.Chk17
import GapK12.Own17
import GapK12.Chk18
import GapK12.Own18
import GapK12.Chk19
import GapK12.Own19
import GapK12.Chk20
import GapK12.Own20
import GapK12.Chk21
import GapK12.Own21
import GapK12.Chk22
import GapK12.Own22
import GapK12.Chk23
import GapK12.Own23
import GapK12.Chk24
import GapK12.Own24
import GapK12.Chk25
import GapK12.Own25
import GapK12.Chk26
import GapK12.Own26
import GapK12.Chk27
import GapK12.Own27
import GapK12.Chk28
import GapK12.Own28
import GapK12.Chk29
import GapK12.Own29
import GapK12.Chk30
import GapK12.Own30
import GapK12.Chk31
import GapK12.Own31
import GapK12.Chk32
import GapK12.Own32
import GapK12.Chk33
import GapK12.Own33
import GapK12.Chk34
import GapK12.Own34
import GapK12.Chk35
import GapK12.Own35
import GapK12.Chk36
import GapK12.Own36
import GapK12.Chk37
import GapK12.Own37
import GapK12.Chk38
import GapK12.Own38
import GapK12.Chk39
import GapK12.Own39
import GapK12.Chk40
import GapK12.Own40
import GapK12.Chk41
import GapK12.Own41
import GapK12.Chk42
import GapK12.Own42
import GapK12.Chk43
import GapK12.Own43
import GapK12.Chk44
import GapK12.Own44
import GapK12.Chk45
import GapK12.Own45
import GapK12.Chk46
import GapK12.Own46
import GapK12.Chk47
import GapK12.Own47
import GapK12.Chk48
import GapK12.Own48
import GapK12.Chk49
import GapK12.Own49
import GapK12.Chk50
import GapK12.Own50
import GapK12.Chk51
import GapK12.Own51
import GapK12.Chk52
import GapK12.Own52
import GapK12.Chk53
import GapK12.Own53
import GapK12.Chk54
import GapK12.Own54
import GapK12.Chk55
import GapK12.Own55
import GapK12.Chk56
import GapK12.Own56
import GapK12.Chk57
import GapK12.Own57
import GapK12.Chk58
import GapK12.Own58
import GapK12.Chk59
import GapK12.Own59
import GapK12.Chk60
import GapK12.Own60
import GapK12.Chk61
import GapK12.Own61
import GapK12.Chk62
import GapK12.Own62
import GapK12.Chk63
import GapK12.Own63

/-! Generated. All facts of the certificate. -/

namespace SuperpermLowerBounds.Tropic.GapA.GapK12

theorem words_ok' : ∀ i, 0 ≤ i → i < 367485 → ∃ l, wordB params dat i l = true := by
  intro i h h'
  rcases Nat.lt_or_ge i 184320 with h0_64 | h0_64
  · rcases Nat.lt_or_ge i 92160 with h0_32 | h0_32
    · rcases Nat.lt_or_ge i 46080 with h0_16 | h0_16
      · rcases Nat.lt_or_ge i 23040 with h0_8 | h0_8
        · rcases Nat.lt_or_ge i 11520 with h0_4 | h0_4
          · rcases Nat.lt_or_ge i 5760 with h0_2 | h0_2
            · exact W0 i (by omega) (by omega)
            · exact W1 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 17280 with h2_4 | h2_4
            · exact W2 i (by omega) (by omega)
            · exact W3 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 34560 with h4_8 | h4_8
          · rcases Nat.lt_or_ge i 28800 with h4_6 | h4_6
            · exact W4 i (by omega) (by omega)
            · exact W5 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 40320 with h6_8 | h6_8
            · exact W6 i (by omega) (by omega)
            · exact W7 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 69120 with h8_16 | h8_16
        · rcases Nat.lt_or_ge i 57600 with h8_12 | h8_12
          · rcases Nat.lt_or_ge i 51840 with h8_10 | h8_10
            · exact W8 i (by omega) (by omega)
            · exact W9 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 63360 with h10_12 | h10_12
            · exact W10 i (by omega) (by omega)
            · exact W11 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 80640 with h12_16 | h12_16
          · rcases Nat.lt_or_ge i 74880 with h12_14 | h12_14
            · exact W12 i (by omega) (by omega)
            · exact W13 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 86400 with h14_16 | h14_16
            · exact W14 i (by omega) (by omega)
            · exact W15 i (by omega) (by omega)
    · rcases Nat.lt_or_ge i 138240 with h16_32 | h16_32
      · rcases Nat.lt_or_ge i 115200 with h16_24 | h16_24
        · rcases Nat.lt_or_ge i 103680 with h16_20 | h16_20
          · rcases Nat.lt_or_ge i 97920 with h16_18 | h16_18
            · exact W16 i (by omega) (by omega)
            · exact W17 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 109440 with h18_20 | h18_20
            · exact W18 i (by omega) (by omega)
            · exact W19 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 126720 with h20_24 | h20_24
          · rcases Nat.lt_or_ge i 120960 with h20_22 | h20_22
            · exact W20 i (by omega) (by omega)
            · exact W21 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 132480 with h22_24 | h22_24
            · exact W22 i (by omega) (by omega)
            · exact W23 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 161280 with h24_32 | h24_32
        · rcases Nat.lt_or_ge i 149760 with h24_28 | h24_28
          · rcases Nat.lt_or_ge i 144000 with h24_26 | h24_26
            · exact W24 i (by omega) (by omega)
            · exact W25 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 155520 with h26_28 | h26_28
            · exact W26 i (by omega) (by omega)
            · exact W27 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 172800 with h28_32 | h28_32
          · rcases Nat.lt_or_ge i 167040 with h28_30 | h28_30
            · exact W28 i (by omega) (by omega)
            · exact W29 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 178560 with h30_32 | h30_32
            · exact W30 i (by omega) (by omega)
            · exact W31 i (by omega) (by omega)
  · rcases Nat.lt_or_ge i 276480 with h32_64 | h32_64
    · rcases Nat.lt_or_ge i 230400 with h32_48 | h32_48
      · rcases Nat.lt_or_ge i 207360 with h32_40 | h32_40
        · rcases Nat.lt_or_ge i 195840 with h32_36 | h32_36
          · rcases Nat.lt_or_ge i 190080 with h32_34 | h32_34
            · exact W32 i (by omega) (by omega)
            · exact W33 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 201600 with h34_36 | h34_36
            · exact W34 i (by omega) (by omega)
            · exact W35 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 218880 with h36_40 | h36_40
          · rcases Nat.lt_or_ge i 213120 with h36_38 | h36_38
            · exact W36 i (by omega) (by omega)
            · exact W37 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 224640 with h38_40 | h38_40
            · exact W38 i (by omega) (by omega)
            · exact W39 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 253440 with h40_48 | h40_48
        · rcases Nat.lt_or_ge i 241920 with h40_44 | h40_44
          · rcases Nat.lt_or_ge i 236160 with h40_42 | h40_42
            · exact W40 i (by omega) (by omega)
            · exact W41 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 247680 with h42_44 | h42_44
            · exact W42 i (by omega) (by omega)
            · exact W43 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 264960 with h44_48 | h44_48
          · rcases Nat.lt_or_ge i 259200 with h44_46 | h44_46
            · exact W44 i (by omega) (by omega)
            · exact W45 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 270720 with h46_48 | h46_48
            · exact W46 i (by omega) (by omega)
            · exact W47 i (by omega) (by omega)
    · rcases Nat.lt_or_ge i 322560 with h48_64 | h48_64
      · rcases Nat.lt_or_ge i 299520 with h48_56 | h48_56
        · rcases Nat.lt_or_ge i 288000 with h48_52 | h48_52
          · rcases Nat.lt_or_ge i 282240 with h48_50 | h48_50
            · exact W48 i (by omega) (by omega)
            · exact W49 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 293760 with h50_52 | h50_52
            · exact W50 i (by omega) (by omega)
            · exact W51 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 311040 with h52_56 | h52_56
          · rcases Nat.lt_or_ge i 305280 with h52_54 | h52_54
            · exact W52 i (by omega) (by omega)
            · exact W53 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 316800 with h54_56 | h54_56
            · exact W54 i (by omega) (by omega)
            · exact W55 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 345600 with h56_64 | h56_64
        · rcases Nat.lt_or_ge i 334080 with h56_60 | h56_60
          · rcases Nat.lt_or_ge i 328320 with h56_58 | h56_58
            · exact W56 i (by omega) (by omega)
            · exact W57 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 339840 with h58_60 | h58_60
            · exact W58 i (by omega) (by omega)
            · exact W59 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 357120 with h60_64 | h60_64
          · rcases Nat.lt_or_ge i 351360 with h60_62 | h60_62
            · exact W60 i (by omega) (by omega)
            · exact W61 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 362880 with h62_64 | h62_64
            · exact W62 i (by omega) (by omega)
            · exact W63 i (by omega) (by omega)

theorem own_ok' : ∀ i, 0 ≤ i → i < 367485 → LimOk 12 (dat.word i (dat.len i)) (dat.lim i (dat.len i)) := by
  intro i h h'
  rcases Nat.lt_or_ge i 184320 with h0_64 | h0_64
  · rcases Nat.lt_or_ge i 92160 with h0_32 | h0_32
    · rcases Nat.lt_or_ge i 46080 with h0_16 | h0_16
      · rcases Nat.lt_or_ge i 23040 with h0_8 | h0_8
        · rcases Nat.lt_or_ge i 11520 with h0_4 | h0_4
          · rcases Nat.lt_or_ge i 5760 with h0_2 | h0_2
            · exact O0 i (by omega) (by omega)
            · exact O1 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 17280 with h2_4 | h2_4
            · exact O2 i (by omega) (by omega)
            · exact O3 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 34560 with h4_8 | h4_8
          · rcases Nat.lt_or_ge i 28800 with h4_6 | h4_6
            · exact O4 i (by omega) (by omega)
            · exact O5 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 40320 with h6_8 | h6_8
            · exact O6 i (by omega) (by omega)
            · exact O7 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 69120 with h8_16 | h8_16
        · rcases Nat.lt_or_ge i 57600 with h8_12 | h8_12
          · rcases Nat.lt_or_ge i 51840 with h8_10 | h8_10
            · exact O8 i (by omega) (by omega)
            · exact O9 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 63360 with h10_12 | h10_12
            · exact O10 i (by omega) (by omega)
            · exact O11 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 80640 with h12_16 | h12_16
          · rcases Nat.lt_or_ge i 74880 with h12_14 | h12_14
            · exact O12 i (by omega) (by omega)
            · exact O13 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 86400 with h14_16 | h14_16
            · exact O14 i (by omega) (by omega)
            · exact O15 i (by omega) (by omega)
    · rcases Nat.lt_or_ge i 138240 with h16_32 | h16_32
      · rcases Nat.lt_or_ge i 115200 with h16_24 | h16_24
        · rcases Nat.lt_or_ge i 103680 with h16_20 | h16_20
          · rcases Nat.lt_or_ge i 97920 with h16_18 | h16_18
            · exact O16 i (by omega) (by omega)
            · exact O17 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 109440 with h18_20 | h18_20
            · exact O18 i (by omega) (by omega)
            · exact O19 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 126720 with h20_24 | h20_24
          · rcases Nat.lt_or_ge i 120960 with h20_22 | h20_22
            · exact O20 i (by omega) (by omega)
            · exact O21 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 132480 with h22_24 | h22_24
            · exact O22 i (by omega) (by omega)
            · exact O23 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 161280 with h24_32 | h24_32
        · rcases Nat.lt_or_ge i 149760 with h24_28 | h24_28
          · rcases Nat.lt_or_ge i 144000 with h24_26 | h24_26
            · exact O24 i (by omega) (by omega)
            · exact O25 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 155520 with h26_28 | h26_28
            · exact O26 i (by omega) (by omega)
            · exact O27 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 172800 with h28_32 | h28_32
          · rcases Nat.lt_or_ge i 167040 with h28_30 | h28_30
            · exact O28 i (by omega) (by omega)
            · exact O29 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 178560 with h30_32 | h30_32
            · exact O30 i (by omega) (by omega)
            · exact O31 i (by omega) (by omega)
  · rcases Nat.lt_or_ge i 276480 with h32_64 | h32_64
    · rcases Nat.lt_or_ge i 230400 with h32_48 | h32_48
      · rcases Nat.lt_or_ge i 207360 with h32_40 | h32_40
        · rcases Nat.lt_or_ge i 195840 with h32_36 | h32_36
          · rcases Nat.lt_or_ge i 190080 with h32_34 | h32_34
            · exact O32 i (by omega) (by omega)
            · exact O33 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 201600 with h34_36 | h34_36
            · exact O34 i (by omega) (by omega)
            · exact O35 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 218880 with h36_40 | h36_40
          · rcases Nat.lt_or_ge i 213120 with h36_38 | h36_38
            · exact O36 i (by omega) (by omega)
            · exact O37 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 224640 with h38_40 | h38_40
            · exact O38 i (by omega) (by omega)
            · exact O39 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 253440 with h40_48 | h40_48
        · rcases Nat.lt_or_ge i 241920 with h40_44 | h40_44
          · rcases Nat.lt_or_ge i 236160 with h40_42 | h40_42
            · exact O40 i (by omega) (by omega)
            · exact O41 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 247680 with h42_44 | h42_44
            · exact O42 i (by omega) (by omega)
            · exact O43 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 264960 with h44_48 | h44_48
          · rcases Nat.lt_or_ge i 259200 with h44_46 | h44_46
            · exact O44 i (by omega) (by omega)
            · exact O45 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 270720 with h46_48 | h46_48
            · exact O46 i (by omega) (by omega)
            · exact O47 i (by omega) (by omega)
    · rcases Nat.lt_or_ge i 322560 with h48_64 | h48_64
      · rcases Nat.lt_or_ge i 299520 with h48_56 | h48_56
        · rcases Nat.lt_or_ge i 288000 with h48_52 | h48_52
          · rcases Nat.lt_or_ge i 282240 with h48_50 | h48_50
            · exact O48 i (by omega) (by omega)
            · exact O49 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 293760 with h50_52 | h50_52
            · exact O50 i (by omega) (by omega)
            · exact O51 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 311040 with h52_56 | h52_56
          · rcases Nat.lt_or_ge i 305280 with h52_54 | h52_54
            · exact O52 i (by omega) (by omega)
            · exact O53 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 316800 with h54_56 | h54_56
            · exact O54 i (by omega) (by omega)
            · exact O55 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 345600 with h56_64 | h56_64
        · rcases Nat.lt_or_ge i 334080 with h56_60 | h56_60
          · rcases Nat.lt_or_ge i 328320 with h56_58 | h56_58
            · exact O56 i (by omega) (by omega)
            · exact O57 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 339840 with h58_60 | h58_60
            · exact O58 i (by omega) (by omega)
            · exact O59 i (by omega) (by omega)
        · rcases Nat.lt_or_ge i 357120 with h60_64 | h60_64
          · rcases Nat.lt_or_ge i 351360 with h60_62 | h60_62
            · exact O60 i (by omega) (by omega)
            · exact O61 i (by omega) (by omega)
          · rcases Nat.lt_or_ge i 362880 with h62_64 | h62_64
            · exact O62 i (by omega) (by omega)
            · exact O63 i (by omega) (by omega)

theorem words_ok : ∀ i < 367485, ∃ l, wordB params dat i l = true := fun i h => words_ok' i (Nat.zero_le i) h

theorem own_ok : ∀ i < 367485, LimOk 12 (dat.word i (dat.len i)) (dat.lim i (dat.len i)) := fun i h => own_ok' i (Nat.zero_le i) h

theorem root_lim : LimOk 12 [] 252 :=
  limOk_of_clash (i1 := 0) (j1 := 8) (j2 := 8) (by norm_num) (by norm_num) (by decide +kernel)

theorem root_edge : ∀ g, Fits 12 252 g → Tgt params dat [] g (2 * 4428245) :=
  rootB_spec (p := params) (by decide) (l := [⟨27,1554,1⟩,⟨26,1554,1⟩,⟨25,1554,1⟩,⟨24,1550,1⟩,⟨23,1551,1⟩,⟨22,1561,1⟩]) (by decide +kernel)

theorem facts : Facts params dat :=
  facts_of (by decide) (by decide) (by decide) words_ok own_ok root_lim (by decide) (by decide) root_edge

end SuperpermLowerBounds.Tropic.GapA.GapK12
