import AlmanacDefs
import General535
import Hit535
namespace Entry535
open SuperpermLowerBounds

def value (g : ℕ) := boundC (3*g+2) (General535.cn g) (General535.bn g) (General535.qn g)

theorem conditional (g : ℕ) (hg : 5≤g) (hCore : LiteralY531.ScalarHit g)
    (hX : Fast535.Hit g (Price534.period g))
    (w : Almanac.Word (3*g+2)) (hw : Almanac.IsSuperpermutation (3*g+2) w) :
    value g ≤ w.length := by
  apply General535.general_bound g hg hCore hX
  intro p hl hp
  obtain ⟨u,v,h⟩ := hw p hp hl
  exact ⟨u,v,h.symm⟩

theorem n20 : value 6 = 2560989430180491339 := by decide +kernel
theorem n26 : value 8 = 419425286517633704584646451 := by decide +kernel
theorem n32 : value 10 = 271619520057477320445585254090991385 := by decide +kernel

theorem scalar20 : LiteralY531.ScalarHit 6 := by
  have ht : (List.range 19).all (fun i => FourY531.left 18 i == FourY531.right 18 i) = true := by decide +kernel
  intro i hi
  exact beq_iff_eq.mp (List.all_eq_true.mp ht i (List.mem_range.mpr (by omega)))
theorem scalar26 : LiteralY531.ScalarHit 8 := by
  have ht : (List.range 25).all (fun i => FourY531.left 24 i == FourY531.right 24 i) = true := by decide +kernel
  intro i hi
  exact beq_iff_eq.mp (List.all_eq_true.mp ht i (List.mem_range.mpr (by omega)))
theorem scalar32 : LiteralY531.ScalarHit 10 := by
  have ht : (List.range 31).all (fun i => FourY531.left 30 i == FourY531.right 30 i) = true := by decide +kernel
  intro i hi
  exact beq_iff_eq.mp (List.all_eq_true.mp ht i (List.mem_range.mpr (by omega)))

theorem word20 (w : Almanac.Word 20) (hw : Almanac.IsSuperpermutation 20 w) :
    2560989430180491339 ≤ w.length := by
  have h := conditional 6 (by decide) scalar20 Fast535.hit20 w hw
  rwa [n20] at h

theorem word26 (w : Almanac.Word 26) (hw : Almanac.IsSuperpermutation 26 w) :
    419425286517633704584646451 ≤ w.length := by
  have h := conditional 8 (by decide) scalar26 Fast535.hit26 w hw
  rwa [n26] at h

theorem word32 (w : Almanac.Word 32) (hw : Almanac.IsSuperpermutation 32 w) :
    271619520057477320445585254090991385 ≤ w.length := by
  have h := conditional 10 (by decide) scalar32 Fast535.hit32 w hw
  rwa [n32] at h

#print axioms conditional
#print axioms word20
#print axioms word26
#print axioms word32
end Entry535
