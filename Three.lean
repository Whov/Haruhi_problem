import ThreeM000
import ThreeM001
import ThreeM002
import ThreeM003
import ThreeM004
import ThreeM005
import ThreeM006
import ThreeM007
import ThreeM008
import ThreeN000
import ThreeN001
import ThreeN002
import ThreeN003
import ThreeN004
import ThreeN005
import ThreeN006
import ThreeN007
import ThreeN008
import ThreeO000
import ThreeO001
import ThreeO002
import ThreeO003
import ThreeO004
import ThreeO005
import ThreeO006
import ThreeO007
import ThreeO008
import ThreeP000
import ThreeP001
import ThreeP002
import ThreeP003
import ThreeP004
import ThreeP005
import ThreeP006
import ThreeP007
import ThreeP008
import ThreeQ000
import ThreeQ001
import ThreeQ002
import ThreeQ003
import ThreeQ004
import ThreeQ005
import ThreeQ006
import ThreeQ007
import ThreeQ008
import ThreeR000
import ThreeR001
import ThreeR002
import ThreeR003
import ThreeR004
import ThreeR005
import ThreeR006
import ThreeR007

/-! 3 chains: every start is closed. -/
namespace Priced
open CoverToChains
theorem bothThree {f : Cert → Bool} {a b : List Cert} (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl
def allThree : List Cert := listThreeM000 ++ (listThreeM001 ++ (listThreeM002 ++ (listThreeM003 ++ (listThreeM004 ++ (listThreeM005 ++ (listThreeM006 ++ (listThreeM007 ++ (listThreeM008 ++ (listThreeN000 ++ (listThreeN001 ++ (listThreeN002 ++ (listThreeN003 ++ (listThreeN004 ++ (listThreeN005 ++ (listThreeN006 ++ (listThreeN007 ++ (listThreeN008 ++ (listThreeO000 ++ (listThreeO001 ++ (listThreeO002 ++ (listThreeO003 ++ (listThreeO004 ++ (listThreeO005 ++ (listThreeO006 ++ (listThreeO007 ++ (listThreeO008 ++ (listThreeP000 ++ (listThreeP001 ++ (listThreeP002 ++ (listThreeP003 ++ (listThreeP004 ++ (listThreeP005 ++ (listThreeP006 ++ (listThreeP007 ++ (listThreeP008 ++ (listThreeQ000 ++ (listThreeQ001 ++ (listThreeQ002 ++ (listThreeQ003 ++ (listThreeQ004 ++ (listThreeQ005 ++ (listThreeQ006 ++ (listThreeQ007 ++ (listThreeQ008 ++ (listThreeR000 ++ (listThreeR001 ++ (listThreeR002 ++ (listThreeR003 ++ (listThreeR004 ++ (listThreeR005 ++ (listThreeR006 ++ (listThreeR007))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem allOKThree : ∀ c ∈ allThree, closed 3 false 200 441 c = true := by
  have h : allThree.all (closed 3 false 200 441) = true := by
    unfold allThree
    exact bothThree okThreeM000 (bothThree okThreeM001 (bothThree okThreeM002 (bothThree okThreeM003 (bothThree okThreeM004 (bothThree okThreeM005 (bothThree okThreeM006 (bothThree okThreeM007 (bothThree okThreeM008 (bothThree okThreeN000 (bothThree okThreeN001 (bothThree okThreeN002 (bothThree okThreeN003 (bothThree okThreeN004 (bothThree okThreeN005 (bothThree okThreeN006 (bothThree okThreeN007 (bothThree okThreeN008 (bothThree okThreeO000 (bothThree okThreeO001 (bothThree okThreeO002 (bothThree okThreeO003 (bothThree okThreeO004 (bothThree okThreeO005 (bothThree okThreeO006 (bothThree okThreeO007 (bothThree okThreeO008 (bothThree okThreeP000 (bothThree okThreeP001 (bothThree okThreeP002 (bothThree okThreeP003 (bothThree okThreeP004 (bothThree okThreeP005 (bothThree okThreeP006 (bothThree okThreeP007 (bothThree okThreeP008 (bothThree okThreeQ000 (bothThree okThreeQ001 (bothThree okThreeQ002 (bothThree okThreeQ003 (bothThree okThreeQ004 (bothThree okThreeQ005 (bothThree okThreeQ006 (bothThree okThreeQ007 (bothThree okThreeQ008 (bothThree okThreeR000 (bothThree okThreeR001 (bothThree okThreeR002 (bothThree okThreeR003 (bothThree okThreeR004 (bothThree okThreeR005 (bothThree okThreeR006 okThreeR007)))))))))))))))))))))))))))))))))))))))))))))))))))
  exact List.all_eq_true.mp h
def setThree : Std.HashSet Trail := Std.HashSet.ofList (allThree.map Cert.path)
theorem completeThree : complete 200 441 1808 36 50 18 1000 (fun p => setThree.contains p) = true := by native_decide
theorem caseThree (ok : numbersOK = true) (F : List (List R)) (h : PricedBridge.Counter F reps)
    (len : F.length = 3) : False := by
  refine no_family ok (q := 3) (more := false) completeThree ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h (by simpa using len)
  intro p hp
  have : p ∈ allThree.map Cert.path := by
    unfold setThree at hp
    rw [Std.HashSet.contains_ofList] at hp
    exact List.contains_iff_mem.mp hp
  obtain ⟨c,hc,e⟩ := List.mem_map.mp this
  exact ⟨c,e,allOKThree c hc⟩
end Priced
