import EightA000
import EightB000
import EightC000
import EightD000
import EightE000
import EightF000

/-! At least 8 chains: every start is closed. -/
namespace Priced
open CoverToChains
theorem bothEight {f : Cert → Bool} {a b : List Cert} (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl
def allEight : List Cert := listEightA000 ++ (listEightB000 ++ (listEightC000 ++ (listEightD000 ++ (listEightE000 ++ (listEightF000)))))
theorem allOKEight : ∀ c ∈ allEight, closed 8 true 200 442 c = true := by
  have h : allEight.all (closed 8 true 200 442) = true := by
    unfold allEight
    exact bothEight okEightA000 (bothEight okEightB000 (bothEight okEightC000 (bothEight okEightD000 (bothEight okEightE000 okEightF000))))
  exact List.all_eq_true.mp h
def setEight : Std.HashSet Trail := Std.HashSet.ofList (allEight.map Cert.path)
theorem completeEight : complete 200 442 2083 36 50 18 1000 (fun p => setEight.contains p) = true := by native_decide
theorem caseEight (ok : numbersOK = true) (F : List (List R)) (h : PricedBridge.Counter F reps)
    (len : 8 ≤ F.length) : False := by
  refine no_family ok (q := 8) (more := true) completeEight ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h (by simpa using len)
  intro p hp
  have : p ∈ allEight.map Cert.path := by
    unfold setEight at hp
    rw [Std.HashSet.contains_ofList] at hp
    exact List.contains_iff_mem.mp hp
  obtain ⟨c,hc,e⟩ := List.mem_map.mp this
  exact ⟨c,e,allOKEight c hc⟩
end Priced
