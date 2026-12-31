import Seven000
import Seven001
import Seven002
import Seven003
import Seven004
import Seven005
import Seven006
import Seven007
import Seven008
import Seven009
import Seven010
import Seven011

/-! 7 chains: every start is closed. -/
namespace Priced
open CoverToChains
private theorem bothSeven {f : Cert → Bool} {a b : List Cert} (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl
def allSeven : List Cert := listSeven000 ++ (listSeven001 ++ (listSeven002 ++ (listSeven003 ++ (listSeven004 ++ (listSeven005 ++ (listSeven006 ++ (listSeven007 ++ (listSeven008 ++ (listSeven009 ++ (listSeven010 ++ (listSeven011)))))))))))
theorem allOKSeven : ∀ c ∈ allSeven, closed 7 false 200 448 c = true := by
  have h : allSeven.all (closed 7 false 200 448) = true := by
    unfold allSeven
    exact bothSeven okSeven000 (bothSeven okSeven001 (bothSeven okSeven002 (bothSeven okSeven003 (bothSeven okSeven004 (bothSeven okSeven005 (bothSeven okSeven006 (bothSeven okSeven007 (bothSeven okSeven008 (bothSeven okSeven009 (bothSeven okSeven010 okSeven011))))))))))
  exact List.all_eq_true.mp h
def setSeven : Std.HashSet Trail := Std.HashSet.ofList (allSeven.map Cert.path)
theorem completeSeven : complete 200 448 2117 40 50 18 1000 (fun p => setSeven.contains p) = true := by native_decide
theorem caseSeven (ok : numbersOK = true) (F : List (List R)) (h : PricedBridge.Counter F reps)
    (len : F.length = 7) : False := by
  refine no_family ok (q := 7) (more := false) completeSeven ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h (by simpa using len)
  intro p hp
  have : p ∈ allSeven.map Cert.path := by
    unfold setSeven at hp
    rw [Std.HashSet.contains_ofList] at hp
    exact List.contains_iff_mem.mp hp
  obtain ⟨c,hc,e⟩ := List.mem_map.mp this
  exact ⟨c,e,allOKSeven c hc⟩
end Priced
