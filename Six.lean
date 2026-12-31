import SixA000
import SixB000
import SixC000
import SixD000
import SixE000
import SixF000
import SixG000

/-! 6 chains: every start is closed. -/
namespace Priced
open CoverToChains
theorem bothSix {f : Cert → Bool} {a b : List Cert} (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl
def allSix : List Cert := listSixA000 ++ (listSixB000 ++ (listSixC000 ++ (listSixD000 ++ (listSixE000 ++ (listSixF000 ++ (listSixG000))))))
theorem allOKSix : ∀ c ∈ allSix, closed 6 false 200 437 c = true := by
  have h : allSix.all (closed 6 false 200 437) = true := by
    unfold allSix
    exact bothSix okSixA000 (bothSix okSixB000 (bothSix okSixC000 (bothSix okSixD000 (bothSix okSixE000 (bothSix okSixF000 okSixG000)))))
  exact List.all_eq_true.mp h
def setSix : Std.HashSet Trail := Std.HashSet.ofList (allSix.map Cert.path)
theorem completeSix : complete 200 437 2081 40 52 18 1000 (fun p => setSix.contains p) = true := by native_decide
theorem caseSix (ok : numbersOK = true) (F : List (List R)) (h : PricedBridge.Counter F reps)
    (len : F.length = 6) : False := by
  refine no_family ok (q := 6) (more := false) completeSix ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h (by simpa using len)
  intro p hp
  have : p ∈ allSix.map Cert.path := by
    unfold setSix at hp
    rw [Std.HashSet.contains_ofList] at hp
    exact List.contains_iff_mem.mp hp
  obtain ⟨c,hc,e⟩ := List.mem_map.mp this
  exact ⟨c,e,allOKSix c hc⟩
end Priced
