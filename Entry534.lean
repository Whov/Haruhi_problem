import AlmanacDefs
import General534
namespace Entry534
open SuperpermLowerBounds

def value (g : ℕ) := boundC (3*g+2) (General534.cn g) (General534.bn g) (General534.qn g)

theorem conditional (g : ℕ) (hg : 5≤g) (hCore : LiteralY531.ScalarHit g)
    (w : Almanac.Word (3*g+2)) (hw : Almanac.IsSuperpermutation (3*g+2) w) :
    value g ≤ w.length := by
  apply General534.general_bound g hg hCore
  intro p hl hp
  obtain ⟨u,v,h⟩ := hw p hp hl
  exact ⟨u,v,h.symm⟩

theorem hit17 : LiteralY531.ScalarHit 5 := by
  have ht : (List.range 16).all (fun i => FourY531.left 15 i == FourY531.right 15 i) = true := by decide +kernel
  intro i hi
  exact beq_iff_eq.mp (List.all_eq_true.mp ht i (List.mem_range.mpr (by omega)))

def old17 : ℕ :=
  let s := Rates514.tariff 5 71 29
  boundC 17 s.c.toNat (s.q.toNat*(8*17-14)) s.q.toNat

theorem exact17 : value 5 = 377929702570921 ∧ value 5 = old17+2 := by decide +kernel
theorem period17 : Price534.period 5 = 30 := by decide +kernel

theorem word17 (w : Almanac.Word 17) (hw : Almanac.IsSuperpermutation 17 w) :
    377929702570921 ≤ w.length := by
  have h := conditional 5 (by decide) hit17 w hw
  rwa [exact17.1] at h

#print axioms word17
#print axioms conditional
#print axioms exact17
#print axioms hit17
end Entry534
