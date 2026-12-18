import ActualPeriod511
namespace Return514
open Defect464 FixedHeld447 PeriodTable464
theorem larger_than_ten (g : Nat) (hg : 6 ≤ g) : 11 ≤ ActualPeriod511.period g := by
  unfold ActualPeriod511.period
  have hm := Nat.mod_lt (g-6) (by decide : 0<6)
  interval_cases h : (g-6)%6 <;> simp only [h]
  all_goals simp only [Cycles511.period6,Cycles511.period7,Cycles511.period8,Cycles511.period9,Cycles511.period10,Cycles511.period11]
  all_goals first
    | omega
    | exact le_trans (by omega) (Nat.le_of_dvd (Nat.lcm_pos (by omega) (by omega)) (Nat.dvd_lcm_left _ _))

theorem returnData (g : Nat) (hg : 6 ≤ g) :
    Transport511.ReturnData g (ActualPeriod511.period g) (g*(2*g+1)) (3*g) :=
  Actual514.of_main g _ (by omega) (le_trans (by omega) (larger_than_ten g hg))
    (ActualPeriod511.actual g _ (by simp) hg)

theorem trace_controls (g : Nat) (hg : 6≤g)
    {α : Type} (held : α) {p : List α} {raw : List Nat}
    (hp : p.length=3*g+1) (hn : (Join471.Trace471.rows held p raw).Nodup) :
    Controls509.Controls g (ActualPeriod511.period g) (g*(2*g+1)+3*g) raw := by
  have hr := larger_than_ten g hg
  have hx : 0 < g*(2*g+1) := Nat.mul_pos (by omega) (by omega)
  exact Transport511.transfer (by omega) (by omega) hx (by omega)
    (returnData g hg) held hp hn

#print axioms trace_controls
#print axioms returnData
end Return514
