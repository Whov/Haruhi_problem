import FiveC000
import FiveC001
import FiveC002
import FiveC003
import FiveC004
import FiveC005
import FiveC006
import FiveC007
import FiveC008
import FiveC009
import FiveC010
import FiveC011
import FiveC012
import FiveC013
import FiveC014
import FiveC015
import FiveC016
import FiveC017
import FiveC018
import FiveC019
import FiveC020
import FiveC021
import FiveC022
import FiveC023
import FiveC024
import FiveC025
import FiveC026
import FiveC027

/-! 5 chains: every start is closed. -/
namespace Priced
open CoverToChains
private theorem bothFiveC {f : Cert → Bool} {a b : List Cert} (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl
def allFiveC : List Cert := listFiveC000 ++ (listFiveC001 ++ (listFiveC002 ++ (listFiveC003 ++ (listFiveC004 ++ (listFiveC005 ++ (listFiveC006 ++ (listFiveC007 ++ (listFiveC008 ++ (listFiveC009 ++ (listFiveC010 ++ (listFiveC011 ++ (listFiveC012 ++ (listFiveC013 ++ (listFiveC014 ++ (listFiveC015 ++ (listFiveC016 ++ (listFiveC017 ++ (listFiveC018 ++ (listFiveC019 ++ (listFiveC020 ++ (listFiveC021 ++ (listFiveC022 ++ (listFiveC023 ++ (listFiveC024 ++ (listFiveC025 ++ (listFiveC026 ++ (listFiveC027)))))))))))))))))))))))))))
theorem allOKFiveC : ∀ c ∈ allFiveC, closed 5 false 200 444 c = true := by
  have h : allFiveC.all (closed 5 false 200 444) = true := by
    unfold allFiveC
    exact bothFiveC okFiveC000 (bothFiveC okFiveC001 (bothFiveC okFiveC002 (bothFiveC okFiveC003 (bothFiveC okFiveC004 (bothFiveC okFiveC005 (bothFiveC okFiveC006 (bothFiveC okFiveC007 (bothFiveC okFiveC008 (bothFiveC okFiveC009 (bothFiveC okFiveC010 (bothFiveC okFiveC011 (bothFiveC okFiveC012 (bothFiveC okFiveC013 (bothFiveC okFiveC014 (bothFiveC okFiveC015 (bothFiveC okFiveC016 (bothFiveC okFiveC017 (bothFiveC okFiveC018 (bothFiveC okFiveC019 (bothFiveC okFiveC020 (bothFiveC okFiveC021 (bothFiveC okFiveC022 (bothFiveC okFiveC023 (bothFiveC okFiveC024 (bothFiveC okFiveC025 (bothFiveC okFiveC026 okFiveC027))))))))))))))))))))))))))
  exact List.all_eq_true.mp h
def setFiveC : Std.HashSet Trail := Std.HashSet.ofList (allFiveC.map Cert.path)
theorem completeFiveC : complete 200 444 2047 40 50 18 1000 (fun p => setFiveC.contains p) = true := by native_decide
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
