import UniformSlotBase553
import SlotGeometry
namespace UniformIndex553
open SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.SlotDetector
open UniformSlot553
set_option maxHeartbeats 2000000

theorem mod_one_wrap {a b : ℕ} (h : b≤a) (hu : a-b<b) : a%b=a-b := by
  rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt hu]

/-- Coordinate of the final row of a full cell, at slot two. -/
theorem index_value (v : ℕ) (hv : 18≤v+7) (i : Fin (v+8)) :
    (index (v:=v) (v+4) 2 i).val = iValue (v+7) i.val := by
  let n := v+7
  have hn : 18≤n := hv
  have hi : i.val≤n := by dsimp [n]; omega
  change cellUValue n (prefixRotateIndex (n+1) (n-1) (n-4)
    (prefixRotateIndex (n+1) n 2 i.val)) = iValue n i.val
  let a := i.val
  change cellUValue n (prefixRotateIndex (n+1) (n-1) (n-4)
    (prefixRotateIndex (n+1) n 2 a)) = iValue n a
  have ha : a≤n := hi
  have rotbelow (x : ℕ) (hx : x+2<n) :
      prefixRotateIndex (n+1) n 2 x = x+2 := by
    unfold prefixRotateIndex
    rw [if_pos (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  have rotnear (x : ℕ) (hx : x<n) (h' : n≤x+2) :
      prefixRotateIndex (n+1) n 2 x = x+2-n := by
    unfold prefixRotateIndex
    rw [if_pos hx,mod_one_wrap (by omega) (by omega)]
    omega
  have back (x : ℕ) (hl : 3≤x) (hu : x<n-1) :
      prefixRotateIndex (n+1) (n-1) (n-4) x = x-3 := by
    unfold prefixRotateIndex
    rw [if_pos hu,mod_one_wrap (by omega) (by omega)]
    omega
  have backlow (x : ℕ) (hx : x<3) :
      prefixRotateIndex (n+1) (n-1) (n-4) x = n-4+x := by
    unfold prefixRotateIndex
    rw [if_pos (by omega),Nat.mod_eq_of_lt (by omega)]
  have backhigh (x : ℕ) (hx : n-1≤x) :
      prefixRotateIndex (n+1) (n-1) (n-4) x = x := by
    unfold prefixRotateIndex
    rw [if_neg (by omega)]
  by_cases h0 : a=0
  · rw [h0,rotbelow 0 (by omega),backlow 2 (by decide)]
    unfold iValue cellUValue
    simp only [ite_true,ite_false,show ¬(n-4+2=0) by omega,
      show n-4+2=n-2 by omega, show ¬(n-2=0) by omega, lt_irrefl]
  by_cases h1 : a=1
  · rw [h1,rotbelow 1 (by omega),back 3 (by decide) (by omega)]
    simp [iValue,cellUValue]
  by_cases hm : a+3<n
  · rw [rotbelow a (by omega),back (a+2) (by omega) (by omega)]
    unfold iValue cellUValue
    simp only [h0,h1,hm,ite_true,ite_false,show ¬(a+2-3=0) by omega,
      show a+2-3<n-2 by omega]
    omega
  by_cases h3 : a+3=n
  · rw [rotbelow a (by omega),backhigh _ (by omega)]
    unfold iValue cellUValue
    simp only [h0,h1,hm,h3,ite_true,ite_false,show ¬(a+2=0) by omega,
      show a+2=n-1 by omega, show ¬(n-1=0) by omega,
      show ¬(n-1<n-2) by omega, show ¬(n-1=n-2) by omega, lt_irrefl]
  by_cases h2 : a+2=n
  · rw [rotnear a (by omega) (by omega),show a+2-n=0 by omega,backlow 0 (by decide)]
    unfold iValue cellUValue
    simp only [h0,h1,hm,h3,h2,ite_true,ite_false,show ¬(n-4+0=0) by omega,
      show n-4+0<n-2 by omega]
    omega
  by_cases hL : a+1=n
  · rw [rotnear a (by omega) (by omega),show a+2-n=1 by omega,backlow 1 (by decide)]
    unfold iValue cellUValue
    simp only [h0,h1,hm,h3,h2,hL,ite_true,ite_false,show ¬(n-4+1=0) by omega,
      show n-4+1<n-2 by omega]
    omega
  have he : a=n := by omega
  rw [show prefixRotateIndex (n+1) n 2 a=a by unfold prefixRotateIndex; rw [if_neg (by omega)],backhigh a (by omega)]
  unfold iValue cellUValue
  simp only [h0,h1,hm,h3,h2,hL,ite_true,ite_false,show ¬(a<n-2) by omega,
    show ¬(a=n-2) by omega, show ¬(a=n-1) by omega]

theorem zeroth_index (v : ℕ) (i : Fin (v+8)) :
    index (v:=v) 0 0 i = cellY (v+7) (by omega) i := by
  apply congrArg (cellY (v+7) (by omega))
  apply Fin.ext
  change prefixRotateIndex (v+8) (v+7) 0 i.val = i.val
  unfold prefixRotateIndex
  split_ifs with h
  · simpa using Nat.mod_eq_of_lt h
  · rfl

#print axioms index_value
end UniformIndex553
