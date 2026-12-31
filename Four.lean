import FourA000
import FourA001
import FourA002
import FourB000
import FourB001
import FourB002
import FourC000
import FourC001
import FourC002
import FourD000
import FourD001
import FourD002
import FourE000
import FourE001
import FourE002
import FourF000
import FourF001
import FourF002
import FourG000

/-! 4 chains: every start is closed. -/
namespace Priced
open CoverToChains
theorem bothFour {f : Cert → Bool} {a b : List Cert} (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl
def allFour : List Cert := listFourA000 ++ (listFourA001 ++ (listFourA002 ++ (listFourB000 ++ (listFourB001 ++ (listFourB002 ++ (listFourC000 ++ (listFourC001 ++ (listFourC002 ++ (listFourD000 ++ (listFourD001 ++ (listFourD002 ++ (listFourE000 ++ (listFourE001 ++ (listFourE002 ++ (listFourF000 ++ (listFourF001 ++ (listFourF002 ++ (listFourG000))))))))))))))))))
theorem allOKFour : ∀ c ∈ allFour, closed 4 false 200 432 c = true := by
  have h : allFour.all (closed 4 false 200 432) = true := by
    unfold allFour
    exact bothFour okFourA000 (bothFour okFourA001 (bothFour okFourA002 (bothFour okFourB000 (bothFour okFourB001 (bothFour okFourB002 (bothFour okFourC000 (bothFour okFourC001 (bothFour okFourC002 (bothFour okFourD000 (bothFour okFourD001 (bothFour okFourD002 (bothFour okFourE000 (bothFour okFourE001 (bothFour okFourE002 (bothFour okFourF000 (bothFour okFourF001 (bothFour okFourF002 okFourG000)))))))))))))))))
  exact List.all_eq_true.mp h
def setFour : Std.HashSet Trail := Std.HashSet.ofList (allFour.map Cert.path)
theorem completeFour : complete 200 432 2112 41 62 18 1000 (fun p => setFour.contains p) = true := by native_decide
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
