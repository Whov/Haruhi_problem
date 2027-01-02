import FiveA000
import FiveA001
import FiveB000
import FiveB001
import FiveC000
import FiveC001
import FiveD000
import FiveD001
import FiveE000
import FiveE001
import FiveF000
import FiveF001

/-! 5 chains: every start is closed. -/
namespace Priced
open CoverToChains
theorem bothFiveC {f : Cert → Bool} {a b : List Cert} (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl
def allFiveC : List Cert := listFiveA000 ++ (listFiveA001 ++ (listFiveB000 ++ (listFiveB001 ++ (listFiveC000 ++ (listFiveC001 ++ (listFiveD000 ++ (listFiveD001 ++ (listFiveE000 ++ (listFiveE001 ++ (listFiveF000 ++ (listFiveF001)))))))))))
theorem allOKFiveC : ∀ c ∈ allFiveC, closed 5 false 200 435 c = true := by
  have h : allFiveC.all (closed 5 false 200 435) = true := by
    unfold allFiveC
    exact bothFiveC okFiveA000 (bothFiveC okFiveA001 (bothFiveC okFiveB000 (bothFiveC okFiveB001 (bothFiveC okFiveC000 (bothFiveC okFiveC001 (bothFiveC okFiveD000 (bothFiveC okFiveD001 (bothFiveC okFiveE000 (bothFiveC okFiveE001 (bothFiveC okFiveF000 okFiveF001))))))))))
  exact List.all_eq_true.mp h
def setFiveC : Std.HashSet Trail := Std.HashSet.ofList (allFiveC.map Cert.path)
theorem completeFiveC : complete 200 435 2057 41 56 18 1000 (fun p => setFiveC.contains p) = true := by native_decide
theorem caseFiveC (ok : numbersOK = true) (F : List (List R)) (h : PricedBridge.Counter F reps)
    (len : F.length = 5) : False := by
  refine no_family ok (q := 5) (more := false) completeFiveC ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h (by simpa using len)
  intro p hp
  have : p ∈ allFiveC.map Cert.path := by
    unfold setFiveC at hp
    rw [Std.HashSet.contains_ofList] at hp
    exact List.contains_iff_mem.mp hp
  obtain ⟨c,hc,e⟩ := List.mem_map.mp this
  exact ⟨c,e,allOKFiveC c hc⟩
end Priced
