import TwoM000
import TwoM001
import TwoM002
import TwoM003
import TwoM004
import TwoM005
import TwoM006
import TwoM007
import TwoM008
import TwoM009
import TwoM010
import TwoM011
import TwoM012
import TwoM013
import TwoM014
import TwoM015
import TwoM016
import TwoN000
import TwoN001
import TwoN002
import TwoN003
import TwoN004
import TwoN005
import TwoN006
import TwoN007
import TwoN008
import TwoN009
import TwoN010
import TwoN011
import TwoN012
import TwoN013
import TwoN014
import TwoN015
import TwoN016
import TwoO000
import TwoO001
import TwoO002
import TwoO003
import TwoO004
import TwoO005
import TwoO006
import TwoO007
import TwoO008
import TwoO009
import TwoO010
import TwoO011
import TwoO012
import TwoO013
import TwoO014
import TwoO015
import TwoO016
import TwoP000
import TwoP001
import TwoP002
import TwoP003
import TwoP004
import TwoP005
import TwoP006
import TwoP007
import TwoP008
import TwoP009
import TwoP010
import TwoP011
import TwoP012
import TwoP013
import TwoP014
import TwoP015
import TwoP016
import TwoQ000
import TwoQ001
import TwoQ002
import TwoQ003
import TwoQ004
import TwoQ005
import TwoQ006
import TwoQ007
import TwoQ008
import TwoQ009
import TwoQ010
import TwoQ011
import TwoQ012
import TwoQ013
import TwoQ014
import TwoQ015
import TwoQ016
import TwoR000
import TwoR001
import TwoR002
import TwoR003
import TwoR004
import TwoR005
import TwoR006
import TwoR007
import TwoR008
import TwoR009
import TwoR010
import TwoR011
import TwoR012
import TwoR013
import TwoS000
import TwoS001
import TwoS002
import TwoS003
import TwoX000

/-! 2 chains: every start is closed. -/
namespace Priced
open CoverToChains
theorem bothTwo {f : Cert → Bool} {a b : List Cert} (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl
def allTwo : List Cert := listTwoM000 ++ (listTwoM001 ++ (listTwoM002 ++ (listTwoM003 ++ (listTwoM004 ++ (listTwoM005 ++ (listTwoM006 ++ (listTwoM007 ++ (listTwoM008 ++ (listTwoM009 ++ (listTwoM010 ++ (listTwoM011 ++ (listTwoM012 ++ (listTwoM013 ++ (listTwoM014 ++ (listTwoM015 ++ (listTwoM016 ++ (listTwoN000 ++ (listTwoN001 ++ (listTwoN002 ++ (listTwoN003 ++ (listTwoN004 ++ (listTwoN005 ++ (listTwoN006 ++ (listTwoN007 ++ (listTwoN008 ++ (listTwoN009 ++ (listTwoN010 ++ (listTwoN011 ++ (listTwoN012 ++ (listTwoN013 ++ (listTwoN014 ++ (listTwoN015 ++ (listTwoN016 ++ (listTwoO000 ++ (listTwoO001 ++ (listTwoO002 ++ (listTwoO003 ++ (listTwoO004 ++ (listTwoO005 ++ (listTwoO006 ++ (listTwoO007 ++ (listTwoO008 ++ (listTwoO009 ++ (listTwoO010 ++ (listTwoO011 ++ (listTwoO012 ++ (listTwoO013 ++ (listTwoO014 ++ (listTwoO015 ++ (listTwoO016 ++ (listTwoP000 ++ (listTwoP001 ++ (listTwoP002 ++ (listTwoP003 ++ (listTwoP004 ++ (listTwoP005 ++ (listTwoP006 ++ (listTwoP007 ++ (listTwoP008 ++ (listTwoP009 ++ (listTwoP010 ++ (listTwoP011 ++ (listTwoP012 ++ (listTwoP013 ++ (listTwoP014 ++ (listTwoP015 ++ (listTwoP016 ++ (listTwoQ000 ++ (listTwoQ001 ++ (listTwoQ002 ++ (listTwoQ003 ++ (listTwoQ004 ++ (listTwoQ005 ++ (listTwoQ006 ++ (listTwoQ007 ++ (listTwoQ008 ++ (listTwoQ009 ++ (listTwoQ010 ++ (listTwoQ011 ++ (listTwoQ012 ++ (listTwoQ013 ++ (listTwoQ014 ++ (listTwoQ015 ++ (listTwoQ016 ++ (listTwoR000 ++ (listTwoR001 ++ (listTwoR002 ++ (listTwoR003 ++ (listTwoR004 ++ (listTwoR005 ++ (listTwoR006 ++ (listTwoR007 ++ (listTwoR008 ++ (listTwoR009 ++ (listTwoR010 ++ (listTwoR011 ++ (listTwoR012 ++ (listTwoR013 ++ (listTwoS000 ++ (listTwoS001 ++ (listTwoS002 ++ (listTwoS003 ++ (listTwoX000)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem allOKTwo : ∀ c ∈ allTwo, closed 2 false 200 436 c = true := by
  have h : allTwo.all (closed 2 false 200 436) = true := by
    unfold allTwo
    exact bothTwo okTwoM000 (bothTwo okTwoM001 (bothTwo okTwoM002 (bothTwo okTwoM003 (bothTwo okTwoM004 (bothTwo okTwoM005 (bothTwo okTwoM006 (bothTwo okTwoM007 (bothTwo okTwoM008 (bothTwo okTwoM009 (bothTwo okTwoM010 (bothTwo okTwoM011 (bothTwo okTwoM012 (bothTwo okTwoM013 (bothTwo okTwoM014 (bothTwo okTwoM015 (bothTwo okTwoM016 (bothTwo okTwoN000 (bothTwo okTwoN001 (bothTwo okTwoN002 (bothTwo okTwoN003 (bothTwo okTwoN004 (bothTwo okTwoN005 (bothTwo okTwoN006 (bothTwo okTwoN007 (bothTwo okTwoN008 (bothTwo okTwoN009 (bothTwo okTwoN010 (bothTwo okTwoN011 (bothTwo okTwoN012 (bothTwo okTwoN013 (bothTwo okTwoN014 (bothTwo okTwoN015 (bothTwo okTwoN016 (bothTwo okTwoO000 (bothTwo okTwoO001 (bothTwo okTwoO002 (bothTwo okTwoO003 (bothTwo okTwoO004 (bothTwo okTwoO005 (bothTwo okTwoO006 (bothTwo okTwoO007 (bothTwo okTwoO008 (bothTwo okTwoO009 (bothTwo okTwoO010 (bothTwo okTwoO011 (bothTwo okTwoO012 (bothTwo okTwoO013 (bothTwo okTwoO014 (bothTwo okTwoO015 (bothTwo okTwoO016 (bothTwo okTwoP000 (bothTwo okTwoP001 (bothTwo okTwoP002 (bothTwo okTwoP003 (bothTwo okTwoP004 (bothTwo okTwoP005 (bothTwo okTwoP006 (bothTwo okTwoP007 (bothTwo okTwoP008 (bothTwo okTwoP009 (bothTwo okTwoP010 (bothTwo okTwoP011 (bothTwo okTwoP012 (bothTwo okTwoP013 (bothTwo okTwoP014 (bothTwo okTwoP015 (bothTwo okTwoP016 (bothTwo okTwoQ000 (bothTwo okTwoQ001 (bothTwo okTwoQ002 (bothTwo okTwoQ003 (bothTwo okTwoQ004 (bothTwo okTwoQ005 (bothTwo okTwoQ006 (bothTwo okTwoQ007 (bothTwo okTwoQ008 (bothTwo okTwoQ009 (bothTwo okTwoQ010 (bothTwo okTwoQ011 (bothTwo okTwoQ012 (bothTwo okTwoQ013 (bothTwo okTwoQ014 (bothTwo okTwoQ015 (bothTwo okTwoQ016 (bothTwo okTwoR000 (bothTwo okTwoR001 (bothTwo okTwoR002 (bothTwo okTwoR003 (bothTwo okTwoR004 (bothTwo okTwoR005 (bothTwo okTwoR006 (bothTwo okTwoR007 (bothTwo okTwoR008 (bothTwo okTwoR009 (bothTwo okTwoR010 (bothTwo okTwoR011 (bothTwo okTwoR012 (bothTwo okTwoR013 (bothTwo okTwoS000 (bothTwo okTwoS001 (bothTwo okTwoS002 (bothTwo okTwoS003 okTwoX000))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact List.all_eq_true.mp h
def setTwo : Std.HashSet Trail := Std.HashSet.ofList (allTwo.map Cert.path)
theorem completeTwo : complete 200 436 2126 44 54 20 1000 (fun p => setTwo.contains p) = true := by native_decide
theorem caseTwo (ok : numbersOK = true) (F : List (List R)) (h : PricedBridge.Counter F reps)
    (len : F.length = 2) : False := by
  refine no_family ok (q := 2) (more := false) completeTwo ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h (by simpa using len)
  intro p hp
  have : p ∈ allTwo.map Cert.path := by
    unfold setTwo at hp
    rw [Std.HashSet.contains_ofList] at hp
    exact List.contains_iff_mem.mp hp
  obtain ⟨c,hc,e⟩ := List.mem_map.mp this
  exact ⟨c,e,allOKTwo c hc⟩
end Priced
