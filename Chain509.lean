import Assembly508
import Run509
namespace Chain509
open SuperpermLowerBounds Stream495 Macro496 Well498 Window482 Grammar483 Cuts484
open Pair497 Literal485 Window489 Run509
theorem rates17 : Rates s17 := by
  unfold Rates
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,by decide⟩
  intro sh ex; cases sh <;> cases ex <;> decide
theorem fit17 : EndpointFits s17 := by unfold EndpointFits; decide +kernel
theorem rates20 : Rates s20 := by
  unfold Rates
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,by decide⟩
  intro sh ex; cases sh <;> cases ex <;> decide
theorem fit20 : EndpointFits s20 := by unfold EndpointFits; decide +kernel
theorem cap17 {L : pieces} (h : S.IsWChain 17 L) (hne : L ≠ [])
    (ms : List Macro) (tail : Nat)
    (he : raw (by decide) h = expandMacroList ms ++ List.replicate tail (0,4)) :
    RunCap s17 (ms.map token) := by
  apply Chain508.runCap _ h rates17 ms tail he
  intro pre ks next post eq hb
  apply Run509.run17 h hne pre ks next post tail eq
  intro x hx
  have hh := hb x hx
  simp only [Binary,token,s17] at hh
  omega

theorem cap20 {L : pieces} (h : S.IsWChain 20 L) (hne : L ≠ [])
    (ms : List Macro) (tail : Nat)
    (he : raw (by decide) h = expandMacroList ms ++ List.replicate tail (0,4)) :
    RunCap s20 (ms.map token) := by
  apply Chain508.runCap _ h rates20 ms tail he
  intro pre ks next post eq hb
  apply Run509.run20 h hne pre ks next post tail eq
  intro x hx
  have hh := hb x hx
  simp only [Binary,token,s20] at hh
  omega

theorem window17 : S.WStatement 17 4116 (119293*150) 119293 := by
  intro L h hw
  have hne : L ≠ [] := by
    intro he
    subst L
    obtain ⟨⟨a,t,he,_⟩,_,_⟩ := hw
    simp [S.wdef] at he
  have hp := Chain508.chainBudget (by decide) h hne (show s17.n = (17:ℤ) by decide)
    rates17 (by unfold Grammar483.Small; decide) fit17 (cap17 h hne)
  unfold ChainC.WindowBound
  apply Int.ofNat_le.mp
  simp only [Nat.cast_add,Nat.cast_mul]
  norm_num [s17] at hp ⊢
  omega

theorem window20 : S.WStatement 20 3490 (142993*150) 142993 := by
  intro L h hw
  have hne : L ≠ [] := by
    intro he
    subst L
    obtain ⟨⟨a,t,he,_⟩,_,_⟩ := hw
    simp [S.wdef] at he
  have hp := Chain508.chainBudget (by decide) h hne (show s20.n = (20:ℤ) by decide)
    rates20 (by unfold Grammar483.Small; decide) fit20 (cap20 h hne)
  unfold ChainC.WindowBound
  apply Int.ofNat_le.mp
  simp only [Nat.cast_add,Nat.cast_mul]
  norm_num [s20] at hp ⊢
  omega


#print axioms window17
#print axioms window20
end Chain509
