import Compare515
import Standalone521

namespace Comparison520

theorem actual_period_shape (g : ℕ) :
    ActualPeriod511.period g=PeriodCompare517.shape ((g-6)/6) ((g-6)%6) := by
  have hi : (g-6)%6 < 6 := Nat.mod_lt _ (by decide)
  unfold ActualPeriod511.period PeriodCompare517.shape
  dsimp only
  generalize (g-6)%6 = j at hi ⊢
  interval_cases j <;> rfl

theorem actual_radius (g : ℕ) (hg : 6≤g) :
    Public65520.returnOne g-1 = Price515.R g := by
  rw [Public65520.period_eq g hg,←actual_period_shape]
  rfl

theorem new_from_archive (g : ℕ) (hg : 6≤g) :
    let r := Public65520.returnOne g-1
    let n := 3*g+2
    let q := Standalone521.qNat g r
    let d := q*(n*n-4*n+1)-Standalone521.cNat g r*(n-1)
    Formula520.newAt n q d = Compare515.newer g := by
  dsimp only
  rw [actual_radius g hg]
  rfl

theorem strict_public (g : ℕ) (hg : 6≤g) :
    Public65520.archived g < Compare515.newer g := by
  have h := Standalone521.strict_archived g hg
  dsimp only at h
  have he := new_from_archive g hg
  dsimp only at he
  exact he ▸ h

theorem strict_all (g : ℕ) (hg : 6≤g) :
    Compare515.old65 g < Compare515.newer g := by
  let r := Public65520.returnOne g-1
  have hr : 10≤r := Standalone521.radius_ge g hg
  have hrx : r≤(3*g+2)^2 := by
    have h := PeriodCompare517.period_upper ((g-6)/6) ((g-6)%6) (Nat.mod_lt _ (by decide))
    rw [←Public65520.period_eq g hg,show 18*((g-6)/6)+20+3*((g-6)%6)=3*g+2 by omega] at h
    exact le_trans (Nat.sub_le ..) h
  have he : Public65520.returnOne g = r+1 := by dsimp [r] at hr ⊢; omega
  have h := strict_public g hg
  rw [Public65520.archived_eq g r hg hr he hrx] at h
  change Formula520.oldAt g (Public65520.returnOne g-1) < Compare515.newer g at h
  rw [actual_radius g hg] at h
  exact h

open SuperpermLowerBounds SuperpermutationBounds in
theorem exceeds_archived (g : ℕ) (hg : 6≤g)
    (w : List (Fin (3*g+2))) (hw : Covers w) :
    Public65520.archived g < w.length := by
  exact lt_of_lt_of_le (strict_public g hg) (General515.general_bound g hg w hw)

#print axioms exceeds_archived
#print axioms strict_public
#print axioms strict_all
end Comparison520
