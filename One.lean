import OneA000
import OneA001
import OneA002
import OneA003
import OneA004
import OneA005
import OneA006
import OneA007
import OneA008
import OneA009
import OneA010
import OneA011
import OneA012
import OneA013
import OneA014
import OneA015
import OneB000
import OneB001
import OneB002
import OneB003
import OneB004
import OneB005
import OneB006
import OneB007
import OneB008
import OneB009
import OneB010
import OneB011
import OneB012
import OneB013
import OneB014
import OneC000
import OneC001
import OneC002
import OneC003
import OneC004
import OneC005
import OneC006
import OneC007
import OneC008
import OneC009
import OneC010
import OneC011
import OneC012
import OneC013
import OneC014
import OneD000
import OneD001
import OneD002
import OneD003
import OneD004
import OneD005
import OneD006
import OneD007
import OneD008
import OneD009
import OneD010
import OneD011
import OneD012
import OneD013
import OneD014
import OneE000
import OneE001
import OneE002
import OneE003
import OneE004
import OneE005
import OneE006
import OneE007
import OneE008
import OneE009
import OneE010
import OneE011
import OneE012
import OneE013
import OneE014
import OneF000
import OneF001
import OneF002
import OneF003
import OneF004
import OneF005
import OneF006
import OneF007
import OneF008
import OneF009
import OneF010
import OneF011
import OneF012
import OneF013
import OneF014
import OneF015

/-! 1 chain: every start is closed. -/
namespace Priced
open CoverToChains
theorem bothOne {f : Cert → Bool} {a b : List Cert} (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl
def allOne : List Cert := listOneA000 ++ (listOneA001 ++ (listOneA002 ++ (listOneA003 ++ (listOneA004 ++ (listOneA005 ++ (listOneA006 ++ (listOneA007 ++ (listOneA008 ++ (listOneA009 ++ (listOneA010 ++ (listOneA011 ++ (listOneA012 ++ (listOneA013 ++ (listOneA014 ++ (listOneA015 ++ (listOneB000 ++ (listOneB001 ++ (listOneB002 ++ (listOneB003 ++ (listOneB004 ++ (listOneB005 ++ (listOneB006 ++ (listOneB007 ++ (listOneB008 ++ (listOneB009 ++ (listOneB010 ++ (listOneB011 ++ (listOneB012 ++ (listOneB013 ++ (listOneB014 ++ (listOneC000 ++ (listOneC001 ++ (listOneC002 ++ (listOneC003 ++ (listOneC004 ++ (listOneC005 ++ (listOneC006 ++ (listOneC007 ++ (listOneC008 ++ (listOneC009 ++ (listOneC010 ++ (listOneC011 ++ (listOneC012 ++ (listOneC013 ++ (listOneC014 ++ (listOneD000 ++ (listOneD001 ++ (listOneD002 ++ (listOneD003 ++ (listOneD004 ++ (listOneD005 ++ (listOneD006 ++ (listOneD007 ++ (listOneD008 ++ (listOneD009 ++ (listOneD010 ++ (listOneD011 ++ (listOneD012 ++ (listOneD013 ++ (listOneD014 ++ (listOneE000 ++ (listOneE001 ++ (listOneE002 ++ (listOneE003 ++ (listOneE004 ++ (listOneE005 ++ (listOneE006 ++ (listOneE007 ++ (listOneE008 ++ (listOneE009 ++ (listOneE010 ++ (listOneE011 ++ (listOneE012 ++ (listOneE013 ++ (listOneE014 ++ (listOneF000 ++ (listOneF001 ++ (listOneF002 ++ (listOneF003 ++ (listOneF004 ++ (listOneF005 ++ (listOneF006 ++ (listOneF007 ++ (listOneF008 ++ (listOneF009 ++ (listOneF010 ++ (listOneF011 ++ (listOneF012 ++ (listOneF013 ++ (listOneF014 ++ (listOneF015)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem allOKOne : ∀ c ∈ allOne, closed 1 false 200 426 c = true := by
  have h : allOne.all (closed 1 false 200 426) = true := by
    unfold allOne
    exact bothOne okOneA000 (bothOne okOneA001 (bothOne okOneA002 (bothOne okOneA003 (bothOne okOneA004 (bothOne okOneA005 (bothOne okOneA006 (bothOne okOneA007 (bothOne okOneA008 (bothOne okOneA009 (bothOne okOneA010 (bothOne okOneA011 (bothOne okOneA012 (bothOne okOneA013 (bothOne okOneA014 (bothOne okOneA015 (bothOne okOneB000 (bothOne okOneB001 (bothOne okOneB002 (bothOne okOneB003 (bothOne okOneB004 (bothOne okOneB005 (bothOne okOneB006 (bothOne okOneB007 (bothOne okOneB008 (bothOne okOneB009 (bothOne okOneB010 (bothOne okOneB011 (bothOne okOneB012 (bothOne okOneB013 (bothOne okOneB014 (bothOne okOneC000 (bothOne okOneC001 (bothOne okOneC002 (bothOne okOneC003 (bothOne okOneC004 (bothOne okOneC005 (bothOne okOneC006 (bothOne okOneC007 (bothOne okOneC008 (bothOne okOneC009 (bothOne okOneC010 (bothOne okOneC011 (bothOne okOneC012 (bothOne okOneC013 (bothOne okOneC014 (bothOne okOneD000 (bothOne okOneD001 (bothOne okOneD002 (bothOne okOneD003 (bothOne okOneD004 (bothOne okOneD005 (bothOne okOneD006 (bothOne okOneD007 (bothOne okOneD008 (bothOne okOneD009 (bothOne okOneD010 (bothOne okOneD011 (bothOne okOneD012 (bothOne okOneD013 (bothOne okOneD014 (bothOne okOneE000 (bothOne okOneE001 (bothOne okOneE002 (bothOne okOneE003 (bothOne okOneE004 (bothOne okOneE005 (bothOne okOneE006 (bothOne okOneE007 (bothOne okOneE008 (bothOne okOneE009 (bothOne okOneE010 (bothOne okOneE011 (bothOne okOneE012 (bothOne okOneE013 (bothOne okOneE014 (bothOne okOneF000 (bothOne okOneF001 (bothOne okOneF002 (bothOne okOneF003 (bothOne okOneF004 (bothOne okOneF005 (bothOne okOneF006 (bothOne okOneF007 (bothOne okOneF008 (bothOne okOneF009 (bothOne okOneF010 (bothOne okOneF011 (bothOne okOneF012 (bothOne okOneF013 (bothOne okOneF014 okOneF015))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact List.all_eq_true.mp h
def setOne : Std.HashSet Trail := Std.HashSet.ofList (allOne.map Cert.path)
theorem completeOne : complete 200 426 2118 41 60 20 1000 (fun p => setOne.contains p) = true := by native_decide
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
