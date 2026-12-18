import Cycles511
import DirectE513
namespace ActualPeriod511
open Function FixedHeld447 Literal470 Defect464 PeriodTable464 DirectE513 Chart511 ExtendPeriod511 Cycles511

def period (g : Nat) : Nat :=
  let k := (g-6)/6
  match (g-6)%6 with
  | 0 => period6 k | 1 => period7 k | 2 => period8 k
  | 3 => period9 k | 4 => period10 k | _ => period11 k

theorem fixed_chart (g j : Nat) (hg : 6≤g) (hj : j≤3*g) :
    (Eidx (3*g))^[period g] j = j := by
  let k := (g-6)/6
  have hm := Nat.mod_lt (g-6) (by decide : 0 < 6)
  have hx : g = 6*k+6+(g-6)%6 := by dsimp [k]; omega
  interval_cases h : (g-6)%6
  · have he : g = 6*k+6 := by omega
    have hm : j < 3*(6*k+6)+1 := by omega
    have hf := period6_all k ⟨j,hm⟩
    have hv := congrArg Fin.val hf
    rw [fin_iter] at hv
    simp only [period,h]
    change (Eidx (3*g))^[period6 k] j = j
    rw [he]
    exact hv
  · have he : g = 6*k+7 := by omega
    have hm : j < 3*(6*k+7)+1 := by omega
    have hf := period7_all k ⟨j,hm⟩
    have hv := congrArg Fin.val hf
    rw [fin_iter] at hv
    simp only [period,h]
    change (Eidx (3*g))^[period7 k] j = j
    rw [he]
    exact hv
  · have he : g = 6*k+8 := by omega
    have hm : j < 3*(6*k+8)+1 := by omega
    have hf := period8_all k ⟨j,hm⟩
    have hv := congrArg Fin.val hf
    rw [fin_iter] at hv
    simp only [period,h]
    change (Eidx (3*g))^[period8 k] j = j
    rw [he]
    exact hv
  · have he : g = 6*k+9 := by omega
    have hm : j < 3*(6*k+9)+1 := by omega
    have hf := period9_all k ⟨j,hm⟩
    have hv := congrArg Fin.val hf
    rw [fin_iter] at hv
    simp only [period,h]
    change (Eidx (3*g))^[period9 k] j = j
    rw [he]
    exact hv
  · have he : g = 6*k+10 := by omega
    have hm : j < 3*(6*k+10)+1 := by omega
    have hf := period10_all k ⟨j,hm⟩
    have hv := congrArg Fin.val hf
    rw [fin_iter] at hv
    simp only [period,h]
    change (Eidx (3*g))^[period10 k] j = j
    rw [he]
    exact hv
  · have he : g = 6*k+11 := by omega
    have hm : j < 3*(6*k+11)+1 := by omega
    have hf := period11_all k ⟨j,hm⟩
    have hv := congrArg Fin.val hf
    rw [fin_iter] at hv
    simp only [period,h]
    change (Eidx (3*g))^[period11 k] j = j
    rw [he]
    exact hv

theorem walk_iter_len (g k : Nat) {α : Type} (p : List α) :
    (((fun q => walk q (E g))^[k]) p).length = p.length := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',walk_len,ih]

theorem iter_table (g k j : Nat) {α : Type} (p : List α) (hp : p.length=3*g+1)
    (hg : 4≤g) (hj : j≤3*g) :
    (((fun q => walk q (E g))^[k]) p)[j]? = p[((Eidx (3*g))^[k]) j]? := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply (Eidx (3*g))]
    rw [walk_chart g j _ ((walk_iter_len g k p).trans hp) hg hj]
    exact ih _ (range _ _ (by omega) hj)

theorem actual (g : Nat) {α : Type} (p : List α) (hp : p.length=3*g+1)
    (hg : 6≤g) : walk p (repeated (E g) (period g)) = p := by
  rw [walk_repeated]
  apply List.ext_getElem (walk_iter_len _ _ _)
  intro j h1 h2
  have hj : j≤3*g := by omega
  have hu := iter_table g (period g) j p hp (by omega) hj
  rw [fixed_chart g j hg hj,List.getElem?_eq_getElem h1,List.getElem?_eq_getElem h2] at hu
  exact Option.some.inj hu

#print axioms actual
end ActualPeriod511
