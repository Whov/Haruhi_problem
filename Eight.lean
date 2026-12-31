import Eight000
import Eight001
import Eight002
import Eight003
import Eight004
import Eight005
import Eight006
import Eight007
import Eight008
import Eight009
import Eight010
import Eight011
import Eight012
import Eight013
import Eight014

/-! At least 8 chains: every start is closed. -/
namespace Priced
open CoverToChains
private theorem bothEight {f : Cert → Bool} {a b : List Cert} (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl
def allEight : List Cert := listEight000 ++ (listEight001 ++ (listEight002 ++ (listEight003 ++ (listEight004 ++ (listEight005 ++ (listEight006 ++ (listEight007 ++ (listEight008 ++ (listEight009 ++ (listEight010 ++ (listEight011 ++ (listEight012 ++ (listEight013 ++ (listEight014))))))))))))))
theorem allOKEight : ∀ c ∈ allEight, closed 8 true 200 452 c = true := by
  have h : allEight.all (closed 8 true 200 452) = true := by
    unfold allEight
    exact bothEight okEight000 (bothEight okEight001 (bothEight okEight002 (bothEight okEight003 (bothEight okEight004 (bothEight okEight005 (bothEight okEight006 (bothEight okEight007 (bothEight okEight008 (bothEight okEight009 (bothEight okEight010 (bothEight okEight011 (bothEight okEight012 (bothEight okEight013 okEight014)))))))))))))
  exact List.all_eq_true.mp h
def setEight : Std.HashSet Trail := Std.HashSet.ofList (allEight.map Cert.path)
theorem completeEight : complete 200 452 2069 50 60 18 1000 (fun p => setEight.contains p) = true := by native_decide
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
