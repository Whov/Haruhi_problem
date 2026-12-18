import Chain508

namespace Chain508
open SuperpermLowerBounds Stream495 Macro496 Well498 Window482 Grammar483 Cuts484 Run507
open Pair497 Literal485 Window489
theorem counts {n : Nat} (hn : 3 ≤ n) {L : pieces} (h : S.IsWChain n L)
    (hne : L ≠ []) (ms : List Macro) (tail : Nat)
    (he : raw hn h = expandMacroList ms ++ List.replicate tail (0,4)) :
    let fin : Token := ⟨tail,deficit n L (L.length-1),4⟩
    steps (ms.map token ++ [fin]) = ((S.wdef n L).length : ℤ) ∧
    deficits (ms.map token ++ [fin]) = ((S.wdef n L).sum : ℤ) := by
  have h1 : (ms.map (fun x => (x.1:ℤ)+1)).sum = ((ms.map fun x => (x.1+1:Nat)).sum : ℤ) := by
    clear he
    induction ms with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one,ih]
  have h2 : (ms.map (fun x => (x.2.1:ℤ))).sum = ((ms.map fun x => (x.2.1:Nat)).sum : ℤ) := by
    clear he h1
    induction ms with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one,ih]
  obtain ⟨hl,hd⟩ := macro_counts hn h hne ms tail he
  simp only [steps,deficits,List.map_append,List.map_map,List.sum_append,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,add_zero,Function.comp_def,token]
  rw [h1,h2,hl,hd]
  simp [Nat.cast_add,Nat.cast_one,add_assoc]

theorem chainBudget {n : Nat} (hn : 6 ≤ n) {L : pieces} (h : S.IsWChain n L)
    (hne : L ≠ []) {s : Tariff} (hsn : s.n = n)
    (hs : Rates s) (ss : Small s) (hf : EndpointFits s)
    (hc : ∀ (ms : List Macro) (tail : Nat), raw (by omega) h =
        expandMacroList ms ++ List.replicate tail (0,4) → RunCap s (ms.map token)) :
    2*s.q*((S.wdef n L).length:ℤ)+2*s.q*(s.n-4) -
      (s.q*(s.n-3)-s.c)*((S.wdef n L).sum:ℤ) ≤ s.q*150 := by
  obtain ⟨ms,tail,he,ht,hw⟩ := well_of_chain hn h hne hsn
  let fin : Token := ⟨tail,deficit n L (L.length-1),4⟩
  have hv : fin.valid s := by
    change (tail:ℤ) ≤ s.n-3 ∧ 0 ≤ ((deficit n L (L.length-1)):ℤ)
    omega
  have hp := Cuts484.window hs ss hf (ms.map token) [fin] hw (hc ms tail he)
    (by simp) (by simpa using hv)
  obtain ⟨hl,hd⟩ := counts (by omega) h hne ms tail he
  change steps (ms.map token ++ [fin]) = _ at hl
  change deficits (ms.map token ++ [fin]) = _ at hd
  rwa [hl,hd] at hp

theorem window17 : S.WStatement 17 4580 (132741*150) 132741 := by
  intro L h hw
  have hne : L ≠ [] := by
    intro he
    subst L
    obtain ⟨⟨a,t,he,_⟩,_,_⟩ := hw
    simp [S.wdef] at he
  have hp := chainBudget (by decide) h hne (show t17.n = (17:ℤ) by decide)
    rates17 (by unfold Grammar483.Small; decide) fit17 (cap17 h hne)
  unfold ChainC.WindowBound
  apply Int.ofNat_le.mp
  simp only [Nat.cast_add,Nat.cast_mul]
  norm_num [t17] at hp ⊢
  omega

theorem window20 : S.WStatement 20 3778 (154793*150) 154793 := by
  intro L h hw
  have hne : L ≠ [] := by
    intro he
    subst L
    obtain ⟨⟨a,t,he,_⟩,_,_⟩ := hw
    simp [S.wdef] at he
  have hp := chainBudget (by decide) h hne (show t20.n = (20:ℤ) by decide)
    rates20 (by unfold Grammar483.Small; decide) fit20 (cap20 h hne)
  unfold ChainC.WindowBound
  apply Int.ofNat_le.mp
  simp only [Nat.cast_add,Nat.cast_mul]
  norm_num [t20] at hp ⊢
  omega

#print axioms window17
#print axioms window20
end Chain508
