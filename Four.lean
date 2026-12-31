import FourM000
import FourM001
import FourM002
import FourM003
import FourM004
import FourN000
import FourN001
import FourN002
import FourN003
import FourN004
import FourO000
import FourO001
import FourO002
import FourO003
import FourO004
import FourP000
import FourP001
import FourP002
import FourP003
import FourP004
import FourQ000
import FourQ001
import FourQ002
import FourQ003
import FourQ004
import FourR000
import FourR001
import FourR002
import FourR003
import FourR004

/-! 4 chains: every start is closed. -/
namespace Priced
open CoverToChains
theorem bothFour {f : Cert → Bool} {a b : List Cert} (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl
def allFour : List Cert := listFourM000 ++ (listFourM001 ++ (listFourM002 ++ (listFourM003 ++ (listFourM004 ++ (listFourN000 ++ (listFourN001 ++ (listFourN002 ++ (listFourN003 ++ (listFourN004 ++ (listFourO000 ++ (listFourO001 ++ (listFourO002 ++ (listFourO003 ++ (listFourO004 ++ (listFourP000 ++ (listFourP001 ++ (listFourP002 ++ (listFourP003 ++ (listFourP004 ++ (listFourQ000 ++ (listFourQ001 ++ (listFourQ002 ++ (listFourQ003 ++ (listFourQ004 ++ (listFourR000 ++ (listFourR001 ++ (listFourR002 ++ (listFourR003 ++ (listFourR004)))))))))))))))))))))))))))))
theorem allOKFour : ∀ c ∈ allFour, closed 4 false 200 442 c = true := by
  have h : allFour.all (closed 4 false 200 442) = true := by
    unfold allFour
    exact bothFour okFourM000 (bothFour okFourM001 (bothFour okFourM002 (bothFour okFourM003 (bothFour okFourM004 (bothFour okFourN000 (bothFour okFourN001 (bothFour okFourN002 (bothFour okFourN003 (bothFour okFourN004 (bothFour okFourO000 (bothFour okFourO001 (bothFour okFourO002 (bothFour okFourO003 (bothFour okFourO004 (bothFour okFourP000 (bothFour okFourP001 (bothFour okFourP002 (bothFour okFourP003 (bothFour okFourP004 (bothFour okFourQ000 (bothFour okFourQ001 (bothFour okFourQ002 (bothFour okFourQ003 (bothFour okFourQ004 (bothFour okFourR000 (bothFour okFourR001 (bothFour okFourR002 (bothFour okFourR003 okFourR004))))))))))))))))))))))))))))
  exact List.all_eq_true.mp h
def setFour : Std.HashSet Trail := Std.HashSet.ofList (allFour.map Cert.path)
theorem completeFour : complete 200 442 1996 40 50 18 1000 (fun p => setFour.contains p) = true := by native_decide
theorem caseFour (ok : numbersOK = true) (F : List (List R)) (h : PricedBridge.Counter F reps)
    (len : F.length = 4) : False := by
  refine no_family ok (q := 4) (more := false) completeFour ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h (by simpa using len)
  intro p hp
  have : p ∈ allFour.map Cert.path := by
    unfold setFour at hp
    rw [Std.HashSet.contains_ofList] at hp
    exact List.contains_iff_mem.mp hp
  obtain ⟨c,hc,e⟩ := List.mem_map.mp this
  exact ⟨c,e,allOKFour c hc⟩
end Priced
