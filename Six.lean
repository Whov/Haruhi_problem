import Six000
import Six001
import Six002
import Six003
import Six004
import Six005
import Six006
import Six007
import Six008
import Six009
import Six010
import Six011
import Six012
import Six013
import Six014

/-! 6 chains: every start is closed. -/
namespace Priced
open CoverToChains
private theorem bothSix {f : Cert → Bool} {a b : List Cert} (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl
def allSix : List Cert := listSix000 ++ (listSix001 ++ (listSix002 ++ (listSix003 ++ (listSix004 ++ (listSix005 ++ (listSix006 ++ (listSix007 ++ (listSix008 ++ (listSix009 ++ (listSix010 ++ (listSix011 ++ (listSix012 ++ (listSix013 ++ (listSix014))))))))))))))
theorem allOKSix : ∀ c ∈ allSix, closed 6 false 200 446 c = true := by
  have h : allSix.all (closed 6 false 200 446) = true := by
    unfold allSix
    exact bothSix okSix000 (bothSix okSix001 (bothSix okSix002 (bothSix okSix003 (bothSix okSix004 (bothSix okSix005 (bothSix okSix006 (bothSix okSix007 (bothSix okSix008 (bothSix okSix009 (bothSix okSix010 (bothSix okSix011 (bothSix okSix012 (bothSix okSix013 okSix014)))))))))))))
  exact List.all_eq_true.mp h
def setSix : Std.HashSet Trail := Std.HashSet.ofList (allSix.map Cert.path)
theorem completeSix : complete 200 446 2085 40 50 18 1000 (fun p => setSix.contains p) = true := by native_decide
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
