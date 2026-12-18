import graph569.P0
import graph569.P1
import graph569.P2
import graph569.P3
import graph569.P4
import graph569.P5
import graph569.P6
import graph569.P7
import graph569.P8
import graph569.P9
import graph569.P10
import graph569.P11
import graph569.P12
import graph569.P13
import graph569.P14
import graph569.P15
import graph569.P16
import graph569.P17
import graph569.P18
import graph569.P19
import graph569.P20
import graph569.P21
import graph569.P22
import graph569.P23
import graph569.P24
import graph569.P25
import graph569.P26
import graph569.P27
import graph569.P28
import graph569.P29
import graph569.P30
import graph569.P31
import graph569.P32
import graph569.P33
import graph569.P34
import graph569.P35
import graph569.P36
namespace Price558.G569
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem allRows (s : Nat) (hs : s < cert.size) (z : Tile) : Packed569.ok cert s z = true := by
  have hh := hs
  rw [sizeEq] at hh
  by_cases hk18 : s < 912
  · by_cases hk9 : s < 480
    · by_cases hk4 : s < 240
      · by_cases hk2 : s < 144
        · by_cases hk1 : s < 96
          · by_cases hk0 : s < 48
            · have h := page0 ⟨s - 0, by omega⟩ z
              have he : 0+(s-0)=s := by omega
              simpa only [rowAt, he, if_pos hs] using h
            · have h := page1 ⟨s - 48, by omega⟩ z
              have he : 48+(s-48)=s := by omega
              simpa only [rowAt, he, if_pos hs] using h
          · have h := page2 ⟨s - 96, by omega⟩ z
            have he : 96+(s-96)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
        · by_cases hk3 : s < 192
          · have h := page3 ⟨s - 144, by omega⟩ z
            have he : 144+(s-144)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
          · have h := page4 ⟨s - 192, by omega⟩ z
            have he : 192+(s-192)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
      · by_cases hk7 : s < 384
        · by_cases hk6 : s < 336
          · by_cases hk5 : s < 288
            · have h := page5 ⟨s - 240, by omega⟩ z
              have he : 240+(s-240)=s := by omega
              simpa only [rowAt, he, if_pos hs] using h
            · have h := page6 ⟨s - 288, by omega⟩ z
              have he : 288+(s-288)=s := by omega
              simpa only [rowAt, he, if_pos hs] using h
          · have h := page7 ⟨s - 336, by omega⟩ z
            have he : 336+(s-336)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
        · by_cases hk8 : s < 432
          · have h := page8 ⟨s - 384, by omega⟩ z
            have he : 384+(s-384)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
          · have h := page9 ⟨s - 432, by omega⟩ z
            have he : 432+(s-432)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
    · by_cases hk14 : s < 720
      · by_cases hk12 : s < 624
        · by_cases hk11 : s < 576
          · by_cases hk10 : s < 528
            · have h := page10 ⟨s - 480, by omega⟩ z
              have he : 480+(s-480)=s := by omega
              simpa only [rowAt, he, if_pos hs] using h
            · have h := page11 ⟨s - 528, by omega⟩ z
              have he : 528+(s-528)=s := by omega
              simpa only [rowAt, he, if_pos hs] using h
          · have h := page12 ⟨s - 576, by omega⟩ z
            have he : 576+(s-576)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
        · by_cases hk13 : s < 672
          · have h := page13 ⟨s - 624, by omega⟩ z
            have he : 624+(s-624)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
          · have h := page14 ⟨s - 672, by omega⟩ z
            have he : 672+(s-672)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
      · by_cases hk16 : s < 816
        · by_cases hk15 : s < 768
          · have h := page15 ⟨s - 720, by omega⟩ z
            have he : 720+(s-720)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
          · have h := page16 ⟨s - 768, by omega⟩ z
            have he : 768+(s-768)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
        · by_cases hk17 : s < 864
          · have h := page17 ⟨s - 816, by omega⟩ z
            have he : 816+(s-816)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
          · have h := page18 ⟨s - 864, by omega⟩ z
            have he : 864+(s-864)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
  · by_cases hk27 : s < 1344
    · by_cases hk23 : s < 1152
      · by_cases hk21 : s < 1056
        · by_cases hk20 : s < 1008
          · by_cases hk19 : s < 960
            · have h := page19 ⟨s - 912, by omega⟩ z
              have he : 912+(s-912)=s := by omega
              simpa only [rowAt, he, if_pos hs] using h
            · have h := page20 ⟨s - 960, by omega⟩ z
              have he : 960+(s-960)=s := by omega
              simpa only [rowAt, he, if_pos hs] using h
          · have h := page21 ⟨s - 1008, by omega⟩ z
            have he : 1008+(s-1008)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
        · by_cases hk22 : s < 1104
          · have h := page22 ⟨s - 1056, by omega⟩ z
            have he : 1056+(s-1056)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
          · have h := page23 ⟨s - 1104, by omega⟩ z
            have he : 1104+(s-1104)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
      · by_cases hk25 : s < 1248
        · by_cases hk24 : s < 1200
          · have h := page24 ⟨s - 1152, by omega⟩ z
            have he : 1152+(s-1152)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
          · have h := page25 ⟨s - 1200, by omega⟩ z
            have he : 1200+(s-1200)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
        · by_cases hk26 : s < 1296
          · have h := page26 ⟨s - 1248, by omega⟩ z
            have he : 1248+(s-1248)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
          · have h := page27 ⟨s - 1296, by omega⟩ z
            have he : 1296+(s-1296)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
    · by_cases hk32 : s < 1584
      · by_cases hk30 : s < 1488
        · by_cases hk29 : s < 1440
          · by_cases hk28 : s < 1392
            · have h := page28 ⟨s - 1344, by omega⟩ z
              have he : 1344+(s-1344)=s := by omega
              simpa only [rowAt, he, if_pos hs] using h
            · have h := page29 ⟨s - 1392, by omega⟩ z
              have he : 1392+(s-1392)=s := by omega
              simpa only [rowAt, he, if_pos hs] using h
          · have h := page30 ⟨s - 1440, by omega⟩ z
            have he : 1440+(s-1440)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
        · by_cases hk31 : s < 1536
          · have h := page31 ⟨s - 1488, by omega⟩ z
            have he : 1488+(s-1488)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
          · have h := page32 ⟨s - 1536, by omega⟩ z
            have he : 1536+(s-1536)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
      · by_cases hk34 : s < 1680
        · by_cases hk33 : s < 1632
          · have h := page33 ⟨s - 1584, by omega⟩ z
            have he : 1584+(s-1584)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
          · have h := page34 ⟨s - 1632, by omega⟩ z
            have he : 1632+(s-1632)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
        · by_cases hk35 : s < 1728
          · have h := page35 ⟨s - 1680, by omega⟩ z
            have he : 1680+(s-1680)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
          · have h := page36 ⟨s - 1728, by omega⟩ z
            have he : 1728+(s-1728)=s := by omega
            simpa only [rowAt, he, if_pos hs] using h
theorem capOk (s : Nat) (hs : s < cert.size) : Packed569.capAt cert s := by
  have hh := hs
  rw [sizeEq] at hh
  by_cases hk18 : s < 912
  · by_cases hk9 : s < 480
    · by_cases hk4 : s < 240
      · by_cases hk2 : s < 144
        · by_cases hk1 : s < 96
          · by_cases hk0 : s < 48
            · have h := cpage0 ⟨s - 0, by omega⟩
              have he : 0+(s-0)=s := by omega
              simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
            · have h := cpage1 ⟨s - 48, by omega⟩
              have he : 48+(s-48)=s := by omega
              simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
          · have h := cpage2 ⟨s - 96, by omega⟩
            have he : 96+(s-96)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
        · by_cases hk3 : s < 192
          · have h := cpage3 ⟨s - 144, by omega⟩
            have he : 144+(s-144)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
          · have h := cpage4 ⟨s - 192, by omega⟩
            have he : 192+(s-192)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
      · by_cases hk7 : s < 384
        · by_cases hk6 : s < 336
          · by_cases hk5 : s < 288
            · have h := cpage5 ⟨s - 240, by omega⟩
              have he : 240+(s-240)=s := by omega
              simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
            · have h := cpage6 ⟨s - 288, by omega⟩
              have he : 288+(s-288)=s := by omega
              simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
          · have h := cpage7 ⟨s - 336, by omega⟩
            have he : 336+(s-336)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
        · by_cases hk8 : s < 432
          · have h := cpage8 ⟨s - 384, by omega⟩
            have he : 384+(s-384)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
          · have h := cpage9 ⟨s - 432, by omega⟩
            have he : 432+(s-432)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
    · by_cases hk14 : s < 720
      · by_cases hk12 : s < 624
        · by_cases hk11 : s < 576
          · by_cases hk10 : s < 528
            · have h := cpage10 ⟨s - 480, by omega⟩
              have he : 480+(s-480)=s := by omega
              simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
            · have h := cpage11 ⟨s - 528, by omega⟩
              have he : 528+(s-528)=s := by omega
              simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
          · have h := cpage12 ⟨s - 576, by omega⟩
            have he : 576+(s-576)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
        · by_cases hk13 : s < 672
          · have h := cpage13 ⟨s - 624, by omega⟩
            have he : 624+(s-624)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
          · have h := cpage14 ⟨s - 672, by omega⟩
            have he : 672+(s-672)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
      · by_cases hk16 : s < 816
        · by_cases hk15 : s < 768
          · have h := cpage15 ⟨s - 720, by omega⟩
            have he : 720+(s-720)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
          · have h := cpage16 ⟨s - 768, by omega⟩
            have he : 768+(s-768)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
        · by_cases hk17 : s < 864
          · have h := cpage17 ⟨s - 816, by omega⟩
            have he : 816+(s-816)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
          · have h := cpage18 ⟨s - 864, by omega⟩
            have he : 864+(s-864)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
  · by_cases hk27 : s < 1344
    · by_cases hk23 : s < 1152
      · by_cases hk21 : s < 1056
        · by_cases hk20 : s < 1008
          · by_cases hk19 : s < 960
            · have h := cpage19 ⟨s - 912, by omega⟩
              have he : 912+(s-912)=s := by omega
              simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
            · have h := cpage20 ⟨s - 960, by omega⟩
              have he : 960+(s-960)=s := by omega
              simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
          · have h := cpage21 ⟨s - 1008, by omega⟩
            have he : 1008+(s-1008)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
        · by_cases hk22 : s < 1104
          · have h := cpage22 ⟨s - 1056, by omega⟩
            have he : 1056+(s-1056)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
          · have h := cpage23 ⟨s - 1104, by omega⟩
            have he : 1104+(s-1104)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
      · by_cases hk25 : s < 1248
        · by_cases hk24 : s < 1200
          · have h := cpage24 ⟨s - 1152, by omega⟩
            have he : 1152+(s-1152)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
          · have h := cpage25 ⟨s - 1200, by omega⟩
            have he : 1200+(s-1200)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
        · by_cases hk26 : s < 1296
          · have h := cpage26 ⟨s - 1248, by omega⟩
            have he : 1248+(s-1248)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
          · have h := cpage27 ⟨s - 1296, by omega⟩
            have he : 1296+(s-1296)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
    · by_cases hk32 : s < 1584
      · by_cases hk30 : s < 1488
        · by_cases hk29 : s < 1440
          · by_cases hk28 : s < 1392
            · have h := cpage28 ⟨s - 1344, by omega⟩
              have he : 1344+(s-1344)=s := by omega
              simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
            · have h := cpage29 ⟨s - 1392, by omega⟩
              have he : 1392+(s-1392)=s := by omega
              simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
          · have h := cpage30 ⟨s - 1440, by omega⟩
            have he : 1440+(s-1440)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
        · by_cases hk31 : s < 1536
          · have h := cpage31 ⟨s - 1488, by omega⟩
            have he : 1488+(s-1488)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
          · have h := cpage32 ⟨s - 1536, by omega⟩
            have he : 1536+(s-1536)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
      · by_cases hk34 : s < 1680
        · by_cases hk33 : s < 1632
          · have h := cpage33 ⟨s - 1584, by omega⟩
            have he : 1584+(s-1584)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
          · have h := cpage34 ⟨s - 1632, by omega⟩
            have he : 1632+(s-1632)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
        · by_cases hk35 : s < 1728
          · have h := cpage35 ⟨s - 1680, by omega⟩
            have he : 1680+(s-1680)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
          · have h := cpage36 ⟨s - 1728, by omega⟩
            have he : 1728+(s-1728)=s := by omega
            simpa only [capAt, he, decide_eq_true_eq, Packed569.capAt] using h
theorem bound (xs : List Tile) (h : ∀ w ∈ cert.forbidden, ¬ w <:+: xs) :
    34*xs.length ≤ 981*losses xs+1060 :=
  Packed569.sound cert (by decide) ⟨by rfl,by rfl,by rfl⟩ (by decide +kernel) allRows capOk xs h
#print axioms bound
end Price558.G569
