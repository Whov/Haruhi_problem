import Entry551
import PortfolioPatch552
import UniformReturn553
import TwoShortWord554
import Word559
import Word569
import Unified566
import Word571

namespace LowerPortfolio
open SuperpermutationLowerBound
open SuperpermutationLowerBound.ChainReturns
open SuperpermutationLowerBound.Refinement.Rates571

noncomputable def r1 (n : Nat) : Nat :=
  if n % 3 = 1 ∧ 19 ≤ n then UniformReturn553.lower (n / 3) else 0
noncomputable def r31 (n : Nat) : Nat :=
  if n % 21 = 10 ∧ 31 ≤ n then TwoShortWord554.boundAt (n / 3) else 0
noncomputable def r34 (n : Nat) : Nat :=
  if n % 21 = 13 ∧ 34 ≤ n then TwoShortWord554.boundAt (n / 3) else 0
noncomputable def r2 (n : Nat) : Nat :=
  if n % 3 = 2 ∧ 26 ≤ n then Unified566.value (n / 3) else 0
noncomputable def r18 (n : Nat) : Nat :=
  if h : n % 18 = 5 ∧ 23 ≤ n then
    let s := Word571.spec (n/18) (by omega)
    bound n (P s) (T s)
  else 0

noncomputable def lower (n : Nat) : Nat :=
  max (Entry551.lower n) (max (PortfolioPatch552.selected n)
    (max (if n=17 then 377929702571000 else 0)
    (max (if n=20 then 2560989430180566447 else 0)
    (max (r1 n) (max (r31 n) (max (r34 n) (max (r2 n) (r18 n))))))))

theorem unfold_r1 (n : Nat) : Almanac.LowerBoundAt n (r1 n) := by
  intro w hw
  unfold r1
  split
  · rename_i h
    have he : 3*(n/3)+1=n := by omega
    have hb := UniformReturn553.checked (n/3) (by omega)
    rw [he] at hb
    exact hb w hw
  · omega

theorem unfold_r31 (n : Nat) : Almanac.LowerBoundAt n (r31 n) := by
  intro w hw
  unfold r31
  split
  · rename_i h
    have hj : 1≤n/21 := by omega
    have he : 3*(7*(n/21)+3)+1=n := by omega
    have hd : 7*(n/21)+3=n/3 := by omega
    have hb := (TwoShortWord554.checked (n/21) hj).1
    rw [he,hd] at hb
    exact hb w hw
  · omega

theorem unfold_r34 (n : Nat) : Almanac.LowerBoundAt n (r34 n) := by
  intro w hw
  unfold r34
  split
  · rename_i h
    have hj : 1≤n/21 := by omega
    have he : 3*(7*(n/21)+4)+1=n := by omega
    have hd : 7*(n/21)+4=n/3 := by omega
    have hb := (TwoShortWord554.checked (n/21) hj).2
    rw [he,hd] at hb
    exact hb w hw
  · omega

theorem unfold_r2 (n : Nat) : Almanac.LowerBoundAt n (r2 n) := by
  intro w hw
  unfold r2
  split
  · rename_i h
    have he : 3*(n/3)+2=n := by omega
    have hb := Unified566.whole (n/3) (by omega)
    rw [he] at hb
    exact hb w hw
  · omega

theorem unfold_r18 (n : Nat) : Almanac.LowerBoundAt n (r18 n) := by
  intro w hw
  unfold r18
  split
  · rename_i h
    have he : (Word571.spec (n/18) (by omega)).x+8=n := by
      change 18*(n/18)-3+8=n
      omega
    exact Word571.word_cast _ n he w hw
  · omega

theorem chk17 (n : Nat) : Almanac.LowerBoundAt n (if n=17 then 377929702571000 else 0) := by
  by_cases h : n=17
  · subst n
    exact Word569.checked
  · intro w hw
    simp [h]

theorem chk20 (n : Nat) : Almanac.LowerBoundAt n (if n=20 then 2560989430180566447 else 0) := by
  by_cases h : n=20
  · subst n
    intro w hw
    exact Word559.lower20 w hw
  · intro w hw
    simp [h]

def Claim : Prop := ∀ n : Nat, 15≤n → Almanac.LowerBoundAt n (lower n)

theorem checked : Claim := by
  intro n hn w hw
  repeat' first | apply Nat.max_le.mpr | apply And.intro
  all_goals first
    | exact Entry551.checked n hn w hw
    | exact PortfolioPatch552.local_checked n w hw
    | exact chk17 n w hw
    | exact chk20 n w hw
    | exact unfold_r1 n w hw
    | exact unfold_r31 n w hw
    | exact unfold_r34 n w hw
    | exact unfold_r2 n w hw
    | exact unfold_r18 n w hw

end LowerPortfolio
