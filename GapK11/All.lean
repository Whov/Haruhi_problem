import GapK11.Chk0
import GapK11.Own0
import GapK11.Chk1
import GapK11.Own1
import GapK11.Chk2
import GapK11.Own2
import GapK11.Chk3
import GapK11.Own3
import GapK11.Chk4
import GapK11.Own4
import GapK11.Chk5
import GapK11.Own5
import GapK11.Chk6
import GapK11.Own6
import GapK11.Chk7
import GapK11.Own7
import GapK11.Chk8
import GapK11.Own8
import GapK11.Chk9
import GapK11.Own9
import GapK11.Chk10
import GapK11.Own10
import GapK11.Chk11
import GapK11.Own11
import GapK11.Chk12
import GapK11.Own12
import GapK11.Chk13
import GapK11.Own13
import GapK11.Chk14
import GapK11.Own14
import GapK11.Chk15
import GapK11.Own15

/-! Generated. All facts of the certificate. -/

namespace SuperpermLowerBounds.Tropic.GapA.GapK11

theorem words_ok' : ∀ i, 0 ≤ i → i < 39667 → ∃ l, wordB params dat i l = true := by
  intro i h h'
  rcases Nat.lt_or_ge i 19968 with h0_16 | h0_16
  · rcases Nat.lt_or_ge i 9984 with h0_8 | h0_8
    · rcases Nat.lt_or_ge i 4992 with h0_4 | h0_4
      · rcases Nat.lt_or_ge i 2496 with h0_2 | h0_2
        · exact W0 i (by omega) (by omega)
        · exact W1 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 7488 with h2_4 | h2_4
        · exact W2 i (by omega) (by omega)
        · exact W3 i (by omega) (by omega)
    · rcases Nat.lt_or_ge i 14976 with h4_8 | h4_8
      · rcases Nat.lt_or_ge i 12480 with h4_6 | h4_6
        · exact W4 i (by omega) (by omega)
        · exact W5 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 17472 with h6_8 | h6_8
        · exact W6 i (by omega) (by omega)
        · exact W7 i (by omega) (by omega)
  · rcases Nat.lt_or_ge i 29952 with h8_16 | h8_16
    · rcases Nat.lt_or_ge i 24960 with h8_12 | h8_12
      · rcases Nat.lt_or_ge i 22464 with h8_10 | h8_10
        · exact W8 i (by omega) (by omega)
        · exact W9 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 27456 with h10_12 | h10_12
        · exact W10 i (by omega) (by omega)
        · exact W11 i (by omega) (by omega)
    · rcases Nat.lt_or_ge i 34944 with h12_16 | h12_16
      · rcases Nat.lt_or_ge i 32448 with h12_14 | h12_14
        · exact W12 i (by omega) (by omega)
        · exact W13 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 37440 with h14_16 | h14_16
        · exact W14 i (by omega) (by omega)
        · exact W15 i (by omega) (by omega)

theorem own_ok' : ∀ i, 0 ≤ i → i < 39667 → LimOk 11 (dat.word i (dat.len i)) (dat.lim i (dat.len i)) := by
  intro i h h'
  rcases Nat.lt_or_ge i 19968 with h0_16 | h0_16
  · rcases Nat.lt_or_ge i 9984 with h0_8 | h0_8
    · rcases Nat.lt_or_ge i 4992 with h0_4 | h0_4
      · rcases Nat.lt_or_ge i 2496 with h0_2 | h0_2
        · exact O0 i (by omega) (by omega)
        · exact O1 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 7488 with h2_4 | h2_4
        · exact O2 i (by omega) (by omega)
        · exact O3 i (by omega) (by omega)
    · rcases Nat.lt_or_ge i 14976 with h4_8 | h4_8
      · rcases Nat.lt_or_ge i 12480 with h4_6 | h4_6
        · exact O4 i (by omega) (by omega)
        · exact O5 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 17472 with h6_8 | h6_8
        · exact O6 i (by omega) (by omega)
        · exact O7 i (by omega) (by omega)
  · rcases Nat.lt_or_ge i 29952 with h8_16 | h8_16
    · rcases Nat.lt_or_ge i 24960 with h8_12 | h8_12
      · rcases Nat.lt_or_ge i 22464 with h8_10 | h8_10
        · exact O8 i (by omega) (by omega)
        · exact O9 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 27456 with h10_12 | h10_12
        · exact O10 i (by omega) (by omega)
        · exact O11 i (by omega) (by omega)
    · rcases Nat.lt_or_ge i 34944 with h12_16 | h12_16
      · rcases Nat.lt_or_ge i 32448 with h12_14 | h12_14
        · exact O12 i (by omega) (by omega)
        · exact O13 i (by omega) (by omega)
      · rcases Nat.lt_or_ge i 37440 with h14_16 | h14_16
        · exact O14 i (by omega) (by omega)
        · exact O15 i (by omega) (by omega)

theorem words_ok : ∀ i < 39667, ∃ l, wordB params dat i l = true := fun i h => words_ok' i (Nat.zero_le i) h

theorem own_ok : ∀ i < 39667, LimOk 11 (dat.word i (dat.len i)) (dat.lim i (dat.len i)) := fun i h => own_ok' i (Nat.zero_le i) h

theorem root_lim : LimOk 11 [] 168 :=
  limOk_of_clash (i1 := 0) (j1 := 7) (j2 := 7) (by norm_num) (by norm_num) (by decide +kernel)

theorem root_edge : ∀ g, Fits 11 168 g → Tgt params dat [] g (2 * 933400) :=
  rootB_spec (p := params) (by decide) (l := [⟨20,204,1⟩,⟨19,204,1⟩,⟨18,212,1⟩,⟨17,207,1⟩,⟨16,220,1⟩,⟨15,211,1⟩,⟨14,218,1⟩,⟨13,206,1⟩,⟨12,208,1⟩,⟨11,215,1⟩,⟨10,221,1⟩]) (by decide +kernel)

theorem facts : Facts params dat :=
  facts_of (by decide) (by decide) (by decide) words_ok own_ok root_lim (by decide) (by decide) root_edge

end SuperpermLowerBounds.Tropic.GapA.GapK11
