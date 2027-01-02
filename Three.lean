import ThreeA000
import ThreeA001
import ThreeA002
import ThreeA003
import ThreeB000
import ThreeB001
import ThreeB002
import ThreeB003
import ThreeB004
import ThreeC000
import ThreeC001
import ThreeC002
import ThreeC003
import ThreeD000
import ThreeD001
import ThreeD002
import ThreeD003
import ThreeE000
import ThreeE001
import ThreeE002
import ThreeE003
import ThreeE004
import ThreeF000
import ThreeF001
import ThreeF002
import ThreeF003
import ThreeF004

/-! 3 chains: every start is closed. -/
namespace Priced
open CoverToChains
theorem bothThree {f : Cert → Bool} {a b : List Cert} (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl
def allThree : List Cert := listThreeA000 ++ (listThreeA001 ++ (listThreeA002 ++ (listThreeA003 ++ (listThreeB000 ++ (listThreeB001 ++ (listThreeB002 ++ (listThreeB003 ++ (listThreeB004 ++ (listThreeC000 ++ (listThreeC001 ++ (listThreeC002 ++ (listThreeC003 ++ (listThreeD000 ++ (listThreeD001 ++ (listThreeD002 ++ (listThreeD003 ++ (listThreeE000 ++ (listThreeE001 ++ (listThreeE002 ++ (listThreeE003 ++ (listThreeE004 ++ (listThreeF000 ++ (listThreeF001 ++ (listThreeF002 ++ (listThreeF003 ++ (listThreeF004))))))))))))))))))))))))))
theorem allOKThree : ∀ c ∈ allThree, closed 3 false 200 430 c = true := by
  have h : allThree.all (closed 3 false 200 430) = true := by
    unfold allThree
    exact bothThree okThreeA000 (bothThree okThreeA001 (bothThree okThreeA002 (bothThree okThreeA003 (bothThree okThreeB000 (bothThree okThreeB001 (bothThree okThreeB002 (bothThree okThreeB003 (bothThree okThreeB004 (bothThree okThreeC000 (bothThree okThreeC001 (bothThree okThreeC002 (bothThree okThreeC003 (bothThree okThreeD000 (bothThree okThreeD001 (bothThree okThreeD002 (bothThree okThreeD003 (bothThree okThreeE000 (bothThree okThreeE001 (bothThree okThreeE002 (bothThree okThreeE003 (bothThree okThreeE004 (bothThree okThreeF000 (bothThree okThreeF001 (bothThree okThreeF002 (bothThree okThreeF003 okThreeF004)))))))))))))))))))))))))
  exact List.all_eq_true.mp h
def setThree : Std.HashSet Trail := Std.HashSet.ofList (allThree.map Cert.path)
theorem completeThree : complete 200 430 2104 41 58 18 1000 (fun p => setThree.contains p) = true := by native_decide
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
