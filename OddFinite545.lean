import AlmanacDefs
import EntryOdd544
import PathTable531
import MixedHit535
import MixedHit23537
namespace OddFinite545
open SuperpermLowerBounds

theorem exact17 : EntryOdd544.value 5 = 377929702570978 := by decide +kernel

theorem word17 (w : Almanac.Word 17) (hw : Almanac.IsSuperpermutation 17 w) :
    377929702570978 ≤ w.length := by
  have h := EntryOdd544.conditional 5 (by decide) (fun i hi => FourY531.core _ _ (by omega) (by omega) hi) Mixed535.hit17 w hw
  rwa [exact17] at h

theorem exact23 : EntryOdd544.value 7 = 27027341914077614362149 := by decide +kernel

theorem word23 (w : Almanac.Word 23) (hw : Almanac.IsSuperpermutation 23 w) :
    27027341914077614362149 ≤ w.length := by
  have h := EntryOdd544.conditional 7 (by decide) (fun i hi => FourY531.core _ _ (by omega) (by omega) hi) MixedHit537.hit23 w hw
  rwa [exact23] at h

#print axioms word23
#print axioms exact23
#print axioms word17
#print axioms exact17
end OddFinite545
