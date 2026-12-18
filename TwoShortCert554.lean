import SuperpermutationLowerBound.Refinement.ReturnMaps
namespace TwoShortCert554
open SuperpermutationLowerBound.Refinement
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def a (s : ℕ) (hs : 7≤s) := cellRho s hs * (cellG s hs)⁻¹^2
def d (s : ℕ) (hs : 7≤s) := (cellRho s hs * (cellG s hs)⁻¹) * a s hs

theorem m10 : (d 30 (by decide))^5 =
    a 30 (by decide) * ((d 30 (by decide))^5)⁻¹ * a 30 (by decide) := by
  apply Equiv.ext
  decide +kernel

theorem m11 : ((d 33 (by decide))^4)⁻¹ =
    a 33 (by decide) * (d 33 (by decide))^4 * a 33 (by decide) := by
  apply Equiv.ext
  decide +kernel

#print axioms m10
#print axioms m11
end TwoShortCert554
