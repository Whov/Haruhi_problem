import TwoA000
import TwoA001
import TwoA002
import TwoA003
import TwoA004
import TwoA005
import TwoA006
import TwoA007
import TwoA008
import TwoA009
import TwoB000
import TwoB001
import TwoB002
import TwoB003
import TwoB004
import TwoB005
import TwoB006
import TwoB007
import TwoB008
import TwoB009
import TwoC000
import TwoC001
import TwoC002
import TwoC003
import TwoC004
import TwoC005
import TwoC006
import TwoC007
import TwoC008
import TwoC009
import TwoD000
import TwoD001
import TwoD002
import TwoD003
import TwoD004
import TwoD005
import TwoD006
import TwoD007
import TwoD008
import TwoD009
import TwoE000
import TwoE001
import TwoE002
import TwoE003
import TwoE004
import TwoE005
import TwoE006
import TwoE007
import TwoE008
import TwoE009
import TwoF000
import TwoF001
import TwoF002
import TwoF003
import TwoF004
import TwoF005
import TwoF006
import TwoF007
import TwoF008
import TwoF009
import TwoG000

/-! 2 chains: every start is closed. -/
namespace Priced
open CoverToChains
theorem bothTwo {f : Cert → Bool} {a b : List Cert} (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl
def allTwo : List Cert := listTwoA000 ++ (listTwoA001 ++ (listTwoA002 ++ (listTwoA003 ++ (listTwoA004 ++ (listTwoA005 ++ (listTwoA006 ++ (listTwoA007 ++ (listTwoA008 ++ (listTwoA009 ++ (listTwoB000 ++ (listTwoB001 ++ (listTwoB002 ++ (listTwoB003 ++ (listTwoB004 ++ (listTwoB005 ++ (listTwoB006 ++ (listTwoB007 ++ (listTwoB008 ++ (listTwoB009 ++ (listTwoC000 ++ (listTwoC001 ++ (listTwoC002 ++ (listTwoC003 ++ (listTwoC004 ++ (listTwoC005 ++ (listTwoC006 ++ (listTwoC007 ++ (listTwoC008 ++ (listTwoC009 ++ (listTwoD000 ++ (listTwoD001 ++ (listTwoD002 ++ (listTwoD003 ++ (listTwoD004 ++ (listTwoD005 ++ (listTwoD006 ++ (listTwoD007 ++ (listTwoD008 ++ (listTwoD009 ++ (listTwoE000 ++ (listTwoE001 ++ (listTwoE002 ++ (listTwoE003 ++ (listTwoE004 ++ (listTwoE005 ++ (listTwoE006 ++ (listTwoE007 ++ (listTwoE008 ++ (listTwoE009 ++ (listTwoF000 ++ (listTwoF001 ++ (listTwoF002 ++ (listTwoF003 ++ (listTwoF004 ++ (listTwoF005 ++ (listTwoF006 ++ (listTwoF007 ++ (listTwoF008 ++ (listTwoF009 ++ (listTwoG000))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem allOKTwo : ∀ c ∈ allTwo, closed 2 false 200 428 c = true := by
  have h : allTwo.all (closed 2 false 200 428) = true := by
    unfold allTwo
    exact bothTwo okTwoA000 (bothTwo okTwoA001 (bothTwo okTwoA002 (bothTwo okTwoA003 (bothTwo okTwoA004 (bothTwo okTwoA005 (bothTwo okTwoA006 (bothTwo okTwoA007 (bothTwo okTwoA008 (bothTwo okTwoA009 (bothTwo okTwoB000 (bothTwo okTwoB001 (bothTwo okTwoB002 (bothTwo okTwoB003 (bothTwo okTwoB004 (bothTwo okTwoB005 (bothTwo okTwoB006 (bothTwo okTwoB007 (bothTwo okTwoB008 (bothTwo okTwoB009 (bothTwo okTwoC000 (bothTwo okTwoC001 (bothTwo okTwoC002 (bothTwo okTwoC003 (bothTwo okTwoC004 (bothTwo okTwoC005 (bothTwo okTwoC006 (bothTwo okTwoC007 (bothTwo okTwoC008 (bothTwo okTwoC009 (bothTwo okTwoD000 (bothTwo okTwoD001 (bothTwo okTwoD002 (bothTwo okTwoD003 (bothTwo okTwoD004 (bothTwo okTwoD005 (bothTwo okTwoD006 (bothTwo okTwoD007 (bothTwo okTwoD008 (bothTwo okTwoD009 (bothTwo okTwoE000 (bothTwo okTwoE001 (bothTwo okTwoE002 (bothTwo okTwoE003 (bothTwo okTwoE004 (bothTwo okTwoE005 (bothTwo okTwoE006 (bothTwo okTwoE007 (bothTwo okTwoE008 (bothTwo okTwoE009 (bothTwo okTwoF000 (bothTwo okTwoF001 (bothTwo okTwoF002 (bothTwo okTwoF003 (bothTwo okTwoF004 (bothTwo okTwoF005 (bothTwo okTwoF006 (bothTwo okTwoF007 (bothTwo okTwoF008 (bothTwo okTwoF009 okTwoG000)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact List.all_eq_true.mp h
def setTwo : Std.HashSet Trail := Std.HashSet.ofList (allTwo.map Cert.path)
theorem completeTwo : complete 200 428 2100 41 58 20 1000 (fun p => setTwo.contains p) = true := by native_decide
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
