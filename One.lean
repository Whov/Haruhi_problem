import OneM000
import OneM001
import OneM002
import OneM003
import OneM004
import OneM005
import OneM006
import OneM007
import OneM008
import OneM009
import OneM010
import OneM011
import OneM012
import OneM013
import OneM014
import OneM015
import OneM016
import OneM017
import OneM018
import OneN000
import OneN001
import OneN002
import OneN003
import OneN004
import OneN005
import OneN006
import OneN007
import OneN008
import OneN009
import OneN010
import OneN011
import OneN012
import OneN013
import OneN014
import OneN015
import OneN016
import OneN017
import OneN018
import OneO000
import OneO001
import OneO002
import OneO003
import OneO004
import OneO005
import OneO006
import OneO007
import OneO008
import OneO009
import OneO010
import OneO011
import OneO012
import OneO013
import OneO014
import OneO015
import OneO016
import OneO017
import OneO018
import OneP000
import OneP001
import OneP002
import OneP003
import OneP004
import OneP005
import OneP006
import OneP007
import OneP008
import OneP009
import OneP010
import OneP011
import OneP012
import OneP013
import OneP014
import OneP015
import OneP016
import OneP017
import OneP018
import OneQ000
import OneQ001
import OneQ002
import OneQ003
import OneQ004
import OneQ005
import OneQ006
import OneQ007
import OneQ008
import OneQ009
import OneQ010
import OneQ011
import OneQ012
import OneQ013
import OneQ014
import OneQ015
import OneQ016
import OneQ017
import OneQ018
import OneR000
import OneR001
import OneR002
import OneR003
import OneR004
import OneR005
import OneR006
import OneR007
import OneR008
import OneR009
import OneR010
import OneR011
import OneR012
import OneR013
import OneR014
import OneR015
import OneR016
import OneR017
import OneR018
import OneX000

/-! 1 chain: every start is closed. -/
namespace Priced
open CoverToChains
theorem bothOne {f : Cert → Bool} {a b : List Cert} (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl
def allOne : List Cert := listOneM000 ++ (listOneM001 ++ (listOneM002 ++ (listOneM003 ++ (listOneM004 ++ (listOneM005 ++ (listOneM006 ++ (listOneM007 ++ (listOneM008 ++ (listOneM009 ++ (listOneM010 ++ (listOneM011 ++ (listOneM012 ++ (listOneM013 ++ (listOneM014 ++ (listOneM015 ++ (listOneM016 ++ (listOneM017 ++ (listOneM018 ++ (listOneN000 ++ (listOneN001 ++ (listOneN002 ++ (listOneN003 ++ (listOneN004 ++ (listOneN005 ++ (listOneN006 ++ (listOneN007 ++ (listOneN008 ++ (listOneN009 ++ (listOneN010 ++ (listOneN011 ++ (listOneN012 ++ (listOneN013 ++ (listOneN014 ++ (listOneN015 ++ (listOneN016 ++ (listOneN017 ++ (listOneN018 ++ (listOneO000 ++ (listOneO001 ++ (listOneO002 ++ (listOneO003 ++ (listOneO004 ++ (listOneO005 ++ (listOneO006 ++ (listOneO007 ++ (listOneO008 ++ (listOneO009 ++ (listOneO010 ++ (listOneO011 ++ (listOneO012 ++ (listOneO013 ++ (listOneO014 ++ (listOneO015 ++ (listOneO016 ++ (listOneO017 ++ (listOneO018 ++ (listOneP000 ++ (listOneP001 ++ (listOneP002 ++ (listOneP003 ++ (listOneP004 ++ (listOneP005 ++ (listOneP006 ++ (listOneP007 ++ (listOneP008 ++ (listOneP009 ++ (listOneP010 ++ (listOneP011 ++ (listOneP012 ++ (listOneP013 ++ (listOneP014 ++ (listOneP015 ++ (listOneP016 ++ (listOneP017 ++ (listOneP018 ++ (listOneQ000 ++ (listOneQ001 ++ (listOneQ002 ++ (listOneQ003 ++ (listOneQ004 ++ (listOneQ005 ++ (listOneQ006 ++ (listOneQ007 ++ (listOneQ008 ++ (listOneQ009 ++ (listOneQ010 ++ (listOneQ011 ++ (listOneQ012 ++ (listOneQ013 ++ (listOneQ014 ++ (listOneQ015 ++ (listOneQ016 ++ (listOneQ017 ++ (listOneQ018 ++ (listOneR000 ++ (listOneR001 ++ (listOneR002 ++ (listOneR003 ++ (listOneR004 ++ (listOneR005 ++ (listOneR006 ++ (listOneR007 ++ (listOneR008 ++ (listOneR009 ++ (listOneR010 ++ (listOneR011 ++ (listOneR012 ++ (listOneR013 ++ (listOneR014 ++ (listOneR015 ++ (listOneR016 ++ (listOneR017 ++ (listOneR018 ++ (listOneX000))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem allOKOne : ∀ c ∈ allOne, closed 1 false 200 434 c = true := by
  have h : allOne.all (closed 1 false 200 434) = true := by
    unfold allOne
    exact bothOne okOneM000 (bothOne okOneM001 (bothOne okOneM002 (bothOne okOneM003 (bothOne okOneM004 (bothOne okOneM005 (bothOne okOneM006 (bothOne okOneM007 (bothOne okOneM008 (bothOne okOneM009 (bothOne okOneM010 (bothOne okOneM011 (bothOne okOneM012 (bothOne okOneM013 (bothOne okOneM014 (bothOne okOneM015 (bothOne okOneM016 (bothOne okOneM017 (bothOne okOneM018 (bothOne okOneN000 (bothOne okOneN001 (bothOne okOneN002 (bothOne okOneN003 (bothOne okOneN004 (bothOne okOneN005 (bothOne okOneN006 (bothOne okOneN007 (bothOne okOneN008 (bothOne okOneN009 (bothOne okOneN010 (bothOne okOneN011 (bothOne okOneN012 (bothOne okOneN013 (bothOne okOneN014 (bothOne okOneN015 (bothOne okOneN016 (bothOne okOneN017 (bothOne okOneN018 (bothOne okOneO000 (bothOne okOneO001 (bothOne okOneO002 (bothOne okOneO003 (bothOne okOneO004 (bothOne okOneO005 (bothOne okOneO006 (bothOne okOneO007 (bothOne okOneO008 (bothOne okOneO009 (bothOne okOneO010 (bothOne okOneO011 (bothOne okOneO012 (bothOne okOneO013 (bothOne okOneO014 (bothOne okOneO015 (bothOne okOneO016 (bothOne okOneO017 (bothOne okOneO018 (bothOne okOneP000 (bothOne okOneP001 (bothOne okOneP002 (bothOne okOneP003 (bothOne okOneP004 (bothOne okOneP005 (bothOne okOneP006 (bothOne okOneP007 (bothOne okOneP008 (bothOne okOneP009 (bothOne okOneP010 (bothOne okOneP011 (bothOne okOneP012 (bothOne okOneP013 (bothOne okOneP014 (bothOne okOneP015 (bothOne okOneP016 (bothOne okOneP017 (bothOne okOneP018 (bothOne okOneQ000 (bothOne okOneQ001 (bothOne okOneQ002 (bothOne okOneQ003 (bothOne okOneQ004 (bothOne okOneQ005 (bothOne okOneQ006 (bothOne okOneQ007 (bothOne okOneQ008 (bothOne okOneQ009 (bothOne okOneQ010 (bothOne okOneQ011 (bothOne okOneQ012 (bothOne okOneQ013 (bothOne okOneQ014 (bothOne okOneQ015 (bothOne okOneQ016 (bothOne okOneQ017 (bothOne okOneQ018 (bothOne okOneR000 (bothOne okOneR001 (bothOne okOneR002 (bothOne okOneR003 (bothOne okOneR004 (bothOne okOneR005 (bothOne okOneR006 (bothOne okOneR007 (bothOne okOneR008 (bothOne okOneR009 (bothOne okOneR010 (bothOne okOneR011 (bothOne okOneR012 (bothOne okOneR013 (bothOne okOneR014 (bothOne okOneR015 (bothOne okOneR016 (bothOne okOneR017 (bothOne okOneR018 okOneX000)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact List.all_eq_true.mp h
def setOne : Std.HashSet Trail := Std.HashSet.ofList (allOne.map Cert.path)
theorem completeOne : complete 200 434 2100 41 54 20 1000 (fun p => setOne.contains p) = true := by native_decide
theorem caseOne (ok : numbersOK = true) (F : List (List R)) (h : PricedBridge.Counter F reps)
    (len : F.length = 1) : False := by
  refine no_family ok (q := 1) (more := false) completeOne ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h (by simpa using len)
  intro p hp
  have : p ∈ allOne.map Cert.path := by
    unfold setOne at hp
    rw [Std.HashSet.contains_ofList] at hp
    exact List.contains_iff_mem.mp hp
  obtain ⟨c,hc,e⟩ := List.mem_map.mp this
  exact ⟨c,e,allOKOne c hc⟩
end Priced
