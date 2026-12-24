import LowerBounds.TropicSound
import LowerBounds.TropicFast
import LowerBounds.TropicS13.Data
import LowerBounds.TropicS13.CheckBasic
import LowerBounds.TropicS13.CheckStates_0
import LowerBounds.TropicS13.CheckStates_1
import LowerBounds.TropicS13.CheckStates_2
import LowerBounds.TropicS13.CheckStates_3
import LowerBounds.TropicS13.CheckStates_4
import LowerBounds.TropicS13.CheckStates_5
import LowerBounds.TropicS13.CheckStates_6
import LowerBounds.TropicS13.CheckStates_7
import LowerBounds.TropicS13.CheckStates_8
import LowerBounds.TropicS13.CheckStates_9
import LowerBounds.TropicS13.CheckStates_10
import LowerBounds.TropicS13.CheckStates_11
import LowerBounds.TropicS13.CheckStates_12
import LowerBounds.TropicS13.CheckStates_13
import LowerBounds.TropicS13.CheckStates_14
import LowerBounds.TropicS13.CheckStates_15
import LowerBounds.TropicS13.CheckStates_16
import LowerBounds.TropicS13.CheckStates_17
import LowerBounds.TropicS13.CheckStates_18
import LowerBounds.TropicS13.CheckStates_19
import LowerBounds.TropicS13.CheckStates_20
import LowerBounds.TropicS13.CheckStates_21
import LowerBounds.TropicS13.CheckStates_22
import LowerBounds.TropicS13.CheckStates_23
import LowerBounds.TropicS13.CheckStates_24
import LowerBounds.TropicS13.CheckStates_25
import LowerBounds.TropicS13.CheckStates_26
import LowerBounds.TropicS13.CheckStates_27
import LowerBounds.TropicS13.CheckStates_28
import LowerBounds.TropicS13.CheckStates_29
import LowerBounds.TropicS13.CheckStates_30
import LowerBounds.TropicS13.CheckStates_31
import LowerBounds.TropicS13.CheckStates_32
import LowerBounds.TropicS13.CheckStates_33
import LowerBounds.TropicS13.CheckStates_34
import LowerBounds.TropicS13.CheckStates_35
import LowerBounds.TropicS13.CheckStates_36
import LowerBounds.TropicS13.CheckStates_37
import LowerBounds.TropicS13.CheckStates_38
import LowerBounds.TropicS13.CheckOver_0
import LowerBounds.TropicS13.CheckOver_1
import LowerBounds.TropicS13.CheckOver_2
import LowerBounds.TropicS13.CheckOver_3
import LowerBounds.TropicS13.CheckOver_4
import LowerBounds.TropicS13.CheckOver_5
import LowerBounds.TropicS13.CheckOver_6
import LowerBounds.TropicS13.CheckOver_7
import LowerBounds.TropicS13.CheckOver_8
import LowerBounds.TropicS13.CheckOver_9
import LowerBounds.TropicS13.CheckOver_10
import LowerBounds.TropicS13.CheckOver_11
import LowerBounds.TropicS13.CheckOver_12
import LowerBounds.TropicS13.CheckOver_13
import LowerBounds.TropicS13.CheckOver_14
import LowerBounds.TropicS13.CheckOver_15
import LowerBounds.TropicS13.CheckOver_16
import LowerBounds.TropicS13.CheckOver_17
import LowerBounds.TropicS13.CheckOver_18
import LowerBounds.TropicS13.CheckOver_19
import LowerBounds.TropicS13.CheckOver_20
import LowerBounds.TropicS13.CheckOver_21
import LowerBounds.TropicS13.CheckOver_22
import LowerBounds.TropicS13.CheckOver_23
import LowerBounds.TropicS13.CheckOver_24
import LowerBounds.TropicS13.CheckOver_25
import LowerBounds.TropicS13.CheckOver_26
import LowerBounds.TropicS13.CheckOver_27
import LowerBounds.TropicS13.CheckOver_28
import LowerBounds.TropicS13.CheckOver_29
import LowerBounds.TropicS13.CheckOver_30
import LowerBounds.TropicS13.CheckOver_31
import LowerBounds.TropicS13.CheckOver_32
import LowerBounds.TropicS13.CheckOver_33
import LowerBounds.TropicS13.CheckOver_34
import LowerBounds.TropicS13.CheckOver_35
import LowerBounds.TropicS13.CheckOver_36
import LowerBounds.TropicS13.CheckOver_37
import LowerBounds.TropicS13.CheckOver_38
import LowerBounds.TropicS13.CheckCegar_0
import LowerBounds.TropicS13.CheckCegar_1
import LowerBounds.TropicS13.CheckCegar_2
import LowerBounds.TropicS13.CheckCegar_3
import LowerBounds.TropicS13.CheckCegar_4
import LowerBounds.TropicS13.CheckCegar_5
import LowerBounds.TropicS13.CheckCegar_6
import LowerBounds.TropicS13.CheckCegar_7
import LowerBounds.TropicS13.CheckCegar_8
import LowerBounds.TropicS13.CheckCegar_9
import LowerBounds.TropicS13.CheckCegar_10
import LowerBounds.TropicS13.CheckCegar_11
import LowerBounds.TropicS13.CheckForb2_0
import LowerBounds.TropicS13.CheckForb2_1
import LowerBounds.TropicS13.CheckForb2_2
import LowerBounds.TropicS13.CheckForb2_3
import LowerBounds.TropicS13.CheckForb2_4
import LowerBounds.TropicS13.CheckForb2_5

namespace SuperpermLowerBounds.Tropic.TropicS13
open SuperpermLowerBounds SuperpermLowerBounds.Tropic SuperpermutationBounds

theorem conditionsC_cert : ConditionsC 13 94 4086 571 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem boundC_cert : boundC 13 94 4086 571 = 6746627286 := by decide +kernel

theorem certValid : CertValid cert where
  hk5 := by decide +kernel
  hk15 := by decide +kernel
  hD1 := by decide +kernel
  hq := by decide +kernel
  hcn := by decide +kernel
  hA := by decide +kernel
  hV := by decide +kernel
  hbase := chk_base
  halpha := fun m hm d hd t ht =>
    checkRangeAux_spec (checkRangeAux_spec (checkRangeAux_spec chk_alpha m (Nat.zero_le _) (by dsimp only [cert] at *; omega)) d (Nat.zero_le _) (by dsimp only [cert] at *; omega)) t (Nat.zero_le _) (by omega)
  hd1 := fun a ha => checkRangeChunked_spec chk_d1 a (Nat.zero_le _) (by dsimp only [cert] at *; omega)
  hcegar := fun fid hfid => cegar_of_check (
    if h0 : fid < 510 then
     if h1 : fid < 284 then
      if h2 : fid < 128 then
       checkRangeAux_spec chk_cegar_0 fid (by omega) (by dsimp only [cert] at *; omega)
      else
       if h3 : fid < 212 then
        checkRangeAux_spec chk_cegar_1 fid (by omega) (by dsimp only [cert] at *; omega)
       else
        checkRangeAux_spec chk_cegar_2 fid (by omega) (by dsimp only [cert] at *; omega)
     else
      if h2 : fid < 362 then
       checkRangeAux_spec chk_cegar_3 fid (by omega) (by dsimp only [cert] at *; omega)
      else
       if h3 : fid < 430 then
        checkRangeAux_spec chk_cegar_4 fid (by omega) (by dsimp only [cert] at *; omega)
       else
        checkRangeAux_spec chk_cegar_5 fid (by omega) (by dsimp only [cert] at *; omega)
    else
     if h1 : fid < 682 then
      if h2 : fid < 558 then
       checkRangeAux_spec chk_cegar_6 fid (by omega) (by dsimp only [cert] at *; omega)
      else
       if h3 : fid < 605 then
        checkRangeAux_spec chk_cegar_7 fid (by omega) (by dsimp only [cert] at *; omega)
       else
        checkRangeAux_spec chk_cegar_8 fid (by omega) (by dsimp only [cert] at *; omega)
     else
      if h2 : fid < 778 then
       checkRangeAux_spec chk_cegar_9 fid (by omega) (by dsimp only [cert] at *; omega)
      else
       if h3 : fid < 884 then
        checkRangeAux_spec chk_cegar_10 fid (by omega) (by dsimp only [cert] at *; omega)
       else
        checkRangeAux_spec chk_cegar_11 fid (by omega) (by dsimp only [cert] at *; omega)
    )
  hforb2 := fun s hs a ha hpm =>
    forb2_of_checkForb2Sym (
    if h0 : s < 72 then
     if h1 : s < 24 then
      checkRangeAux_spec chk_forb2_0 s (by omega) (by dsimp only [cert] at *; omega)
     else
      if h2 : s < 48 then
       checkRangeAux_spec chk_forb2_1 s (by omega) (by dsimp only [cert] at *; omega)
      else
       checkRangeAux_spec chk_forb2_2 s (by omega) (by dsimp only [cert] at *; omega)
    else
     if h1 : s < 96 then
      checkRangeAux_spec chk_forb2_3 s (by omega) (by dsimp only [cert] at *; omega)
     else
      if h2 : s < 120 then
       checkRangeAux_spec chk_forb2_4 s (by omega) (by dsimp only [cert] at *; omega)
      else
       checkRangeAux_spec chk_forb2_5 s (by omega) (by dsimp only [cert] at *; omega)
    ) a ha hpm
  hstates := fun u hu =>
    if h0 : u < 19456 then
     if h1 : u < 9216 then
      if h2 : u < 4096 then
       if h3 : u < 2048 then
        if h4 : u < 1024 then
         checkRangeChunked_spec chk_states_0 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_states_1 u (by omega) (by dsimp only [cert] at *; omega)
       else
        if h4 : u < 3072 then
         checkRangeChunked_spec chk_states_2 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_states_3 u (by omega) (by dsimp only [cert] at *; omega)
      else
       if h3 : u < 6144 then
        if h4 : u < 5120 then
         checkRangeChunked_spec chk_states_4 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_states_5 u (by omega) (by dsimp only [cert] at *; omega)
       else
        if h4 : u < 7168 then
         checkRangeChunked_spec chk_states_6 u (by omega) (by dsimp only [cert] at *; omega)
        else
         if h5 : u < 8192 then
          checkRangeChunked_spec chk_states_7 u (by omega) (by dsimp only [cert] at *; omega)
         else
          checkRangeChunked_spec chk_states_8 u (by omega) (by dsimp only [cert] at *; omega)
     else
      if h2 : u < 14336 then
       if h3 : u < 11264 then
        if h4 : u < 10240 then
         checkRangeChunked_spec chk_states_9 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_states_10 u (by omega) (by dsimp only [cert] at *; omega)
       else
        if h4 : u < 12288 then
         checkRangeChunked_spec chk_states_11 u (by omega) (by dsimp only [cert] at *; omega)
        else
         if h5 : u < 13312 then
          checkRangeChunked_spec chk_states_12 u (by omega) (by dsimp only [cert] at *; omega)
         else
          checkRangeChunked_spec chk_states_13 u (by omega) (by dsimp only [cert] at *; omega)
      else
       if h3 : u < 16384 then
        if h4 : u < 15360 then
         checkRangeChunked_spec chk_states_14 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_states_15 u (by omega) (by dsimp only [cert] at *; omega)
       else
        if h4 : u < 17408 then
         checkRangeChunked_spec chk_states_16 u (by omega) (by dsimp only [cert] at *; omega)
        else
         if h5 : u < 18432 then
          checkRangeChunked_spec chk_states_17 u (by omega) (by dsimp only [cert] at *; omega)
         else
          checkRangeChunked_spec chk_states_18 u (by omega) (by dsimp only [cert] at *; omega)
    else
     if h1 : u < 29696 then
      if h2 : u < 24576 then
       if h3 : u < 21504 then
        if h4 : u < 20480 then
         checkRangeChunked_spec chk_states_19 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_states_20 u (by omega) (by dsimp only [cert] at *; omega)
       else
        if h4 : u < 22528 then
         checkRangeChunked_spec chk_states_21 u (by omega) (by dsimp only [cert] at *; omega)
        else
         if h5 : u < 23552 then
          checkRangeChunked_spec chk_states_22 u (by omega) (by dsimp only [cert] at *; omega)
         else
          checkRangeChunked_spec chk_states_23 u (by omega) (by dsimp only [cert] at *; omega)
      else
       if h3 : u < 26624 then
        if h4 : u < 25600 then
         checkRangeChunked_spec chk_states_24 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_states_25 u (by omega) (by dsimp only [cert] at *; omega)
       else
        if h4 : u < 27648 then
         checkRangeChunked_spec chk_states_26 u (by omega) (by dsimp only [cert] at *; omega)
        else
         if h5 : u < 28672 then
          checkRangeChunked_spec chk_states_27 u (by omega) (by dsimp only [cert] at *; omega)
         else
          checkRangeChunked_spec chk_states_28 u (by omega) (by dsimp only [cert] at *; omega)
     else
      if h2 : u < 34816 then
       if h3 : u < 31744 then
        if h4 : u < 30720 then
         checkRangeChunked_spec chk_states_29 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_states_30 u (by omega) (by dsimp only [cert] at *; omega)
       else
        if h4 : u < 32768 then
         checkRangeChunked_spec chk_states_31 u (by omega) (by dsimp only [cert] at *; omega)
        else
         if h5 : u < 33792 then
          checkRangeChunked_spec chk_states_32 u (by omega) (by dsimp only [cert] at *; omega)
         else
          checkRangeChunked_spec chk_states_33 u (by omega) (by dsimp only [cert] at *; omega)
      else
       if h3 : u < 36864 then
        if h4 : u < 35840 then
         checkRangeChunked_spec chk_states_34 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_states_35 u (by omega) (by dsimp only [cert] at *; omega)
       else
        if h4 : u < 37888 then
         checkRangeChunked_spec chk_states_36 u (by omega) (by dsimp only [cert] at *; omega)
        else
         if h5 : u < 38912 then
          checkRangeChunked_spec chk_states_37 u (by omega) (by dsimp only [cert] at *; omega)
         else
          checkRangeChunked_spec chk_states_38 u (by omega) (by dsimp only [cert] at *; omega)
  hroot := fun a ha => checkRangeChunked_spec chk_root a (Nat.zero_le _) (by dsimp only [cert] at *; omega)
  hpairs := fun s hs a ha =>
    checkRangeChunked_spec (checkRangeChunked_spec chk_pairs s (Nat.zero_le _) (by dsimp only [cert] at *; omega)) a (Nat.zero_le _) (by dsimp only [cert] at *; omega)
  hover := fun u hu =>
    if h0 : u < 19456 then
     if h1 : u < 9216 then
      if h2 : u < 4096 then
       if h3 : u < 2048 then
        if h4 : u < 1024 then
         checkRangeChunked_spec chk_over_0 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_over_1 u (by omega) (by dsimp only [cert] at *; omega)
       else
        if h4 : u < 3072 then
         checkRangeChunked_spec chk_over_2 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_over_3 u (by omega) (by dsimp only [cert] at *; omega)
      else
       if h3 : u < 6144 then
        if h4 : u < 5120 then
         checkRangeChunked_spec chk_over_4 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_over_5 u (by omega) (by dsimp only [cert] at *; omega)
       else
        if h4 : u < 7168 then
         checkRangeChunked_spec chk_over_6 u (by omega) (by dsimp only [cert] at *; omega)
        else
         if h5 : u < 8192 then
          checkRangeChunked_spec chk_over_7 u (by omega) (by dsimp only [cert] at *; omega)
         else
          checkRangeChunked_spec chk_over_8 u (by omega) (by dsimp only [cert] at *; omega)
     else
      if h2 : u < 14336 then
       if h3 : u < 11264 then
        if h4 : u < 10240 then
         checkRangeChunked_spec chk_over_9 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_over_10 u (by omega) (by dsimp only [cert] at *; omega)
       else
        if h4 : u < 12288 then
         checkRangeChunked_spec chk_over_11 u (by omega) (by dsimp only [cert] at *; omega)
        else
         if h5 : u < 13312 then
          checkRangeChunked_spec chk_over_12 u (by omega) (by dsimp only [cert] at *; omega)
         else
          checkRangeChunked_spec chk_over_13 u (by omega) (by dsimp only [cert] at *; omega)
      else
       if h3 : u < 16384 then
        if h4 : u < 15360 then
         checkRangeChunked_spec chk_over_14 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_over_15 u (by omega) (by dsimp only [cert] at *; omega)
       else
        if h4 : u < 17408 then
         checkRangeChunked_spec chk_over_16 u (by omega) (by dsimp only [cert] at *; omega)
        else
         if h5 : u < 18432 then
          checkRangeChunked_spec chk_over_17 u (by omega) (by dsimp only [cert] at *; omega)
         else
          checkRangeChunked_spec chk_over_18 u (by omega) (by dsimp only [cert] at *; omega)
    else
     if h1 : u < 29696 then
      if h2 : u < 24576 then
       if h3 : u < 21504 then
        if h4 : u < 20480 then
         checkRangeChunked_spec chk_over_19 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_over_20 u (by omega) (by dsimp only [cert] at *; omega)
       else
        if h4 : u < 22528 then
         checkRangeChunked_spec chk_over_21 u (by omega) (by dsimp only [cert] at *; omega)
        else
         if h5 : u < 23552 then
          checkRangeChunked_spec chk_over_22 u (by omega) (by dsimp only [cert] at *; omega)
         else
          checkRangeChunked_spec chk_over_23 u (by omega) (by dsimp only [cert] at *; omega)
      else
       if h3 : u < 26624 then
        if h4 : u < 25600 then
         checkRangeChunked_spec chk_over_24 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_over_25 u (by omega) (by dsimp only [cert] at *; omega)
       else
        if h4 : u < 27648 then
         checkRangeChunked_spec chk_over_26 u (by omega) (by dsimp only [cert] at *; omega)
        else
         if h5 : u < 28672 then
          checkRangeChunked_spec chk_over_27 u (by omega) (by dsimp only [cert] at *; omega)
         else
          checkRangeChunked_spec chk_over_28 u (by omega) (by dsimp only [cert] at *; omega)
     else
      if h2 : u < 34816 then
       if h3 : u < 31744 then
        if h4 : u < 30720 then
         checkRangeChunked_spec chk_over_29 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_over_30 u (by omega) (by dsimp only [cert] at *; omega)
       else
        if h4 : u < 32768 then
         checkRangeChunked_spec chk_over_31 u (by omega) (by dsimp only [cert] at *; omega)
        else
         if h5 : u < 33792 then
          checkRangeChunked_spec chk_over_32 u (by omega) (by dsimp only [cert] at *; omega)
         else
          checkRangeChunked_spec chk_over_33 u (by omega) (by dsimp only [cert] at *; omega)
      else
       if h3 : u < 36864 then
        if h4 : u < 35840 then
         checkRangeChunked_spec chk_over_34 u (by omega) (by dsimp only [cert] at *; omega)
        else
         checkRangeChunked_spec chk_over_35 u (by omega) (by dsimp only [cert] at *; omega)
       else
        if h4 : u < 37888 then
         checkRangeChunked_spec chk_over_36 u (by omega) (by dsimp only [cert] at *; omega)
        else
         if h5 : u < 38912 then
          checkRangeChunked_spec chk_over_37 u (by omega) (by dsimp only [cert] at *; omega)
         else
          checkRangeChunked_spec chk_over_38 u (by omega) (by dsimp only [cert] at *; omega)

/-- `S(13) ≥ 6746627286`, by a collision-automaton certificate and Theorem C. -/
theorem covers_length_ge_6746627286 : ∀ w : List (Fin 13), Covers w → 6746627286 ≤ w.length := by
  have h := covers_length_ge_boundC_of_tropic certValid conditionsC_cert
  change ∀ w : List (Fin cert.k), Covers w → boundC cert.k cert.cn cert.bn cert.q ≤ w.length at h
  simpa [cert, boundC_cert] using h

end SuperpermLowerBounds.Tropic.TropicS13

#print axioms SuperpermLowerBounds.Tropic.TropicS13.covers_length_ge_6746627286
