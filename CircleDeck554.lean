import Deck554
import alternation.AlternatingActualReturn

namespace CircleDeck554
open Equiv
open SuperpermutationLowerBound.Refinement.ChainReturns
open SuperpermutationBounds.ChainReturns
open scoped Fin.NatCast
set_option maxHeartbeats 2500000

theorem letters_inj (n : ℕ) (hn : 7≤n) : Function.Injective (circleLetter n hn) := by
  intro i j h
  have H := congrArg Fin.val h
  simp only [circleLetter_val,circleLetterValue] at H
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  split_ifs at H <;> omega

theorem shift (n : ℕ) (hn : 7≤n) (q : ℕ) (i : Fin n) :
    ((circleS n hn)⁻¹ ^ q) (circleLetter n hn i) =
      circleLetter n hn (((finRotate n)⁻¹ ^ q) i) := by
  exact permutation_intertwines_power _ _ _
    (permutation_intertwines_inverse _ _ _ (circleLetter_rotate n hn)) q i

theorem circle_order (n : ℕ) (hn : 7≤n) : (circleS n hn)^n=1 := by
  letI : NeZero n := ⟨by omega⟩
  rw [←inv_eq_one,←inv_pow]
  apply Equiv.ext
  intro i
  by_cases hi : i.val=0
  · have hz : (circleS n hn)⁻¹ (0:Fin (n+1))=0 := by
      apply (circleS n hn).injective
      simp
      symm
      apply Fin.ext
      rfl
    rw [show i=0 from Fin.ext hi]
    exact permutation_power_fixes _ _ hz n
  · obtain ⟨j,rfl⟩ := circleLetter_covers_nonzero n hn i hi
    rw [shift,rotation_inv_pow]
    simp


-- Use a positive alphabet parameter where the shifted transposition is used.
def point (n : ℕ) (hn : 7≤n) (k u : ℕ) : Fin n :=
  ((finRotate n)⁻¹ ^ (7*k)) ⟨u%n,Nat.mod_lt _ (by omega)⟩

theorem point_val (n : ℕ) (hn : 7≤n) (k u : ℕ) (hk : 7*k+2≤n) (hu : u≤1) :
    (point n hn k u).val = if k=0 then u else n+u-7*k := by
  letI : NeZero n := ⟨by omega⟩
  unfold point
  rw [rotation_inv_pow,Fin.val_sub]
  simp only [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : u<n),
    Nat.mod_eq_of_lt (by omega : 7*k<n)]
  by_cases h : k=0
  · subst k
    simp [Nat.mod_eq_of_lt (by omega : u<n),Nat.add_comm, Nat.mod_add_mod]
  · rw [if_neg h,Nat.mod_eq_of_lt (by omega : n-7*k+u<n)]
    omega

theorem deck_swap (n : ℕ) (hn : 7≤n) (k : ℕ) :
    Deck554.shifted ((circleS n hn)⁻¹^7) (circleTau n hn) k =
    Equiv.swap (circleLetter n hn (point n hn k 0))
      (circleLetter n hn (point n hn k 1)) := by
  unfold Deck554.shifted
  rw [←pow_mul]
  have h0 : circleLetter n hn (⟨0,by omega⟩ : Fin n) = ⟨1,by omega⟩ := by
    apply Fin.ext; simp [circleLetterValue]
  have h1 : circleLetter n hn (⟨1,by omega⟩ : Fin n) = ⟨3,by omega⟩ := by
    apply Fin.ext; simp [circleLetterValue,show ¬(1+1=n) by omega]
  unfold circleTau
  rw [←h0,←h1,←Equiv.swap_apply_apply,shift,shift]
  simp [point,Nat.mod_eq_of_lt (by omega : 1<n)]

theorem commute_swaps (n : ℕ) (hn : 7≤n) (i j : ℕ)
    (hi : 7*i+2≤n) (hj : 7*j+2≤n) :
    Commute (Deck554.shifted ((circleS n hn)⁻¹^7) (circleTau n hn) i)
      (Deck554.shifted ((circleS n hn)⁻¹^7) (circleTau n hn) j) := by
  by_cases he : i=j
  · subst j
    exact Commute.refl _
  rw [deck_swap,deck_swap]
  apply Equiv.Perm.Disjoint.commute
  apply Equiv.Perm.disjoint_swap_swap
  have ij (u v : ℕ) (hu : u≤1) (hv : v≤1) :
      circleLetter n hn (point n hn i u) ≠ circleLetter n hn (point n hn j v) := by
    intro h
    have H := congrArg Fin.val (letters_inj n hn h)
    rw [point_val n hn i u hi hu, point_val n hn j v hj hv] at H
    split_ifs at H <;> omega
  have inner (k : ℕ) (hk : 7*k+2≤n) :
      circleLetter n hn (point n hn k 0) ≠ circleLetter n hn (point n hn k 1) := by
    intro h
    have H := congrArg Fin.val (letters_inj n hn h)
    rw [point_val n hn k 0 hk (by decide),point_val n hn k 1 hk (by decide)] at H
    split_ifs at H <;> omega
  simp [inner i hi,inner j hj,ij 0 0 (by decide) (by decide),
    ij 0 1 (by decide) (by decide),ij 1 0 (by decide) (by decide),
    ij 1 1 (by decide) (by decide)]
end CircleDeck554
