import Whole571
import bridge.GenericTransfer
import AlmanacDefs

namespace Word571
open SuperpermutationLowerBound SuperpermutationLowerBound.Refinement
open SuperpermutationLowerBound.Refinement.Return562
open SuperpermutationLowerBound.Refinement.Rates571
open SuperpermutationLowerBound.ChainReturns
set_option maxHeartbeats 7000000

def spec (h : ℕ) (hh : 1≤h) : Size := ⟨h,18*h-3,hh,by omega⟩

theorem admissible (S : Size) : Admissible (S.x+8-1) (P S) (T S) := by
  obtain ⟨hp,ht,hm⟩ := P_upperT S
  have hn : (22:ℕ)≤S.x+8-1 := by have := S.eq;have := S.pos;omega
  have hh : (22:ℚ) ≤ ((S.x+8-1:ℕ):ℚ) := by exact_mod_cast hn
  constructor
  · omega
  · exact hp
  · exact ht
  · linarith
  · have mul := mul_le_mul_of_nonneg_left (show (5:ℚ)≤((S.x+8-1:ℕ):ℚ)-4 by linarith)
        (show 0≤T S by linarith)
    linarith

theorem word (S : Size) (w : Almanac.Word (S.x+8)) (hw : Almanac.IsSuperpermutation (S.x+8) w) :
    bound (S.x+8) (P S) (T S) ≤ w.length := by
  apply word_bound_of_actualPacking (by omega)
  · exact admissible S
  · intro p hp s
    have H := Whole571.actual S s
    simpa only [show S.x+8-1-2=S.x+5 by omega] using H
  · intro u hu hn
    obtain ⟨a,b,he⟩ := hw u hn hu
    exact ⟨a,b,he.symm⟩

theorem word_cast (S : Size) (K : ℕ) (e : S.x+8=K) :
    ∀ (w : Almanac.Word K) (hw : Almanac.IsSuperpermutation K w),
      bound K (P S) (T S) ≤ w.length := by
  subst K
  exact word S

def Claim : Prop :=
  ∀ (h : ℕ) (hh : 1≤h) (w : Almanac.Word (18*h+5))
    (hw : Almanac.IsSuperpermutation (18*h+5) w),
    bound (18*h+5) (P (spec h hh)) (T (spec h hh)) ≤ w.length

theorem checked : Claim := by
  intro h hh
  have e : (spec h hh).x+8=18*h+5 := by simp [spec];omega
  exact word_cast (spec h hh) _ e

theorem value23 :
    bound 23 (P (spec 1 (by decide))) (T (spec 1 (by decide))) =
      27027341914081599813846 := by
  unfold bound lam intercept P T slope mu Rates563.mu endp Size.b571 Size.cap571 Size.c571 Size.r571 Size.b3
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem value41 :
    bound 41 (P (spec 2 (by decide))) (T (spec 2 (by decide))) =
      34288866657085956445675553296110043352793743959893 := by
  unfold bound lam intercept P T slope mu Rates563.mu endp Size.b571 Size.cap571 Size.c571 Size.r571 Size.b3
  dsimp only
  rw [←Int.ceil_toNat,Rat.ceil_def']
  decide +kernel

theorem lower23 : Almanac.LowerBoundAt 23 27027341914081599813846 := by
  intro w hw
  have H := checked 1 (by decide) w hw
  rwa [value23] at H

theorem lower41 : Almanac.LowerBoundAt 41 34288866657085956445675553296110043352793743959893 := by
  intro w hw
  have H := checked 2 (by decide) w hw
  rwa [value41] at H

#print axioms checked
#print axioms lower23
#print axioms lower41
end Word571
