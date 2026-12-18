import Binary501
import Crop450

namespace Gap502
open FixedHeld447 Defect464 Literal470 Period448 Assembly448 Switch449 Crop450 Join471.Trace471

theorem period_eq (g : Nat) : period g 2 = Pack474.P g := by
  simp [period,A,B,Pack474.P,Nat.mul_comm]

theorem forbid_return {α : Type} {p : List α} {raw pre ds post : List Nat}
    {u e i j : Nat} (hn : NoRepeat p raw)
    (he : raw = pre ++ ds ++ e::post) (hu : ds.head? = some u)
    (hi : i < p.length-u) (hj : j < p.length-e)
    (hc : ∀ q : List α, q.length = p.length → (walk q ds).rotate j = q.rotate i) :
    False := by
  apply hn pre ds u e post i j hu he hi hj
  exact (hc (walk p pre) (walk_len p pre)).symm

theorem pure_cap {α : Type} {p : List α} {raw pre post : List Nat}
    {g e : Nat} (hg : 3 ≤ g) (hp : p.length = 3*g+1) (he : e ≤ 2)
    (hn : NoRepeat p raw) :
    raw ≠ pre ++ repeated (longWord (3*g)) (Pack474.P g) ++ e::post := by
  intro h
  apply forbid_return hn h (u:=0) (i:=0) (j:=0)
  · have hh : 0 < Pack474.P g := by rw [←period_eq]; exact period_pos g 2 hg
    cases hP : Pack474.P g with
    | zero => omega
    | succ m =>
      rw [repeated_succ]
      have hD : 3*g-2 = (3*g-3)+1 := by omega
      simp [longWord,hD,List.replicate_succ]
  · omega
  · omega
  · intro q hq
    have hp' : q.length = 3*g+2-2+1 := by omega
    have hh := literal_return g 2 q hp' hg (by decide)
    simpa only [period_eq,show 3*g+2-2 = 3*g by omega,longWord,repeated,List.rotate_zero] using hh

theorem interior_cap {α : Type} {p : List α} {raw pre post : List Nat}
    {g e : Nat} (hg : 3 ≤ g) (hp : p.length = 3*g+1) (he : e ≤ 2)
    (hn : NoRepeat p raw) :
    raw ≠ pre ++ ([2] ++ shortWord (3*g) ++
      repeated (longWord (3*g)) (Pack474.P g-1)) ++ e::post := by
  intro h
  apply forbid_return hn h (u:=2) (i:=0) (j:=2)
  · rfl
  · omega
  · omega
  · intro q hq
    have hp' : q.length = 3*g+2-2+1 := by omega
    have hh := literal_single_switch g 2 q hp' hg (by decide)
    simpa only [period_eq,show 3*g+2-2 = 3*g by omega,longWord,shortWord,repeated,List.rotate_zero] using hh

theorem directional_crop {α : Type} {p : List α} {raw pre post : List Nat}
    {g e : Nat} (hg : 3 ≤ g) (hp : p.length = 3*g+1) (he : e ≤ 2)
    (hn : NoRepeat p raw) :
    raw ≠ pre ++ rawCrop g ++ e::post := by
  intro h
  apply forbid_return hn h (u:=0) (i:=0) (j:=2)
  · have hD : 3*g-2 = (3*g-3)+1 := by omega
    obtain ⟨k,rfl⟩ : ∃ k, g = k+1 := ⟨g-1,by omega⟩
    rw [show k+1 = k.succ by omega]
    simp [rawCrop,longRaw,List.replicate_succ,List.flatten_cons,show 3*k+3-2 = (3*k)+1 by omega,Nat.mul_add]
  · omega
  · omega
  · intro q hq
    simpa using literal_mid_return g q (hq.trans hp) hg

open Macro496 Pair497 Window489 Stream495 SuperpermLowerBounds

theorem actual_forbidden_crops {g : Nat} (hg : 3 ≤ g) {L : pieces}
    (h : S.IsWChain (3*g+2) L) (hne : L ≠ [])
    (pre ms : List Macro) (next : Macro) (post : List Macro) (tail : Nat)
    (eq : raw (by omega) h =
      expandMacroList (pre++ms++next::post) ++ List.replicate tail (0,4))
    (hb : ∀ x ∈ ms, x.2.1 = 2 ∧ x.2.2 = 4 ∧ (x.1 = 3*g-2 ∨ x.1 = 3*g-3))
    (hp : 0 < next.1) :
    let ds := ms.flatMap (Binary501.binaryWord g) ++ [0]
    ∀ a b e, e ≤ 2 →
      ds ≠ a ++ repeated (longWord (3*g)) (Pack474.P g) ++ e::b ∧
      ds ≠ a ++ ([2] ++ shortWord (3*g) ++
        repeated (longWord (3*g)) (Pack474.P g-1)) ++ e::b ∧
      ds ≠ a ++ rawCrop g ++ e::b := by
  obtain ⟨p,a,hl,_,hn⟩ := Binary501.binary_trace_full_endpoint (by omega) h hne pre ms next post tail eq hb hp
  have hh := noRepeat_of_trace a p _ hn
  dsimp only
  intro x y e he
  exact ⟨pure_cap hg hl he hh, interior_cap hg hl he hh, directional_crop hg hl he hh⟩

#print axioms actual_forbidden_crops
#print axioms pure_cap
#print axioms interior_cap
#print axioms directional_crop
end Gap502
