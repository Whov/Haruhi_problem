import SevenA000
import SevenB000
import SevenC000
import SevenD000
import SevenE000
import SevenF000

/-! 7 chains: every start is closed. -/
namespace Priced
open CoverToChains
theorem bothSeven {f : Cert → Bool} {a b : List Cert} (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl
def allSeven : List Cert := listSevenA000 ++ (listSevenB000 ++ (listSevenC000 ++ (listSevenD000 ++ (listSevenE000 ++ (listSevenF000)))))
theorem allOKSeven : ∀ c ∈ allSeven, closed 7 false 200 440 c = true := by
  have h : allSeven.all (closed 7 false 200 440) = true := by
    unfold allSeven
    exact bothSeven okSevenA000 (bothSeven okSevenB000 (bothSeven okSevenC000 (bothSeven okSevenD000 (bothSeven okSevenE000 okSevenF000))))
  exact List.all_eq_true.mp h
def setSeven : Std.HashSet Trail := Std.HashSet.ofList (allSeven.map Cert.path)
theorem completeSeven : complete 200 440 2058 36 50 18 1000 (fun p => setSeven.contains p) = true := by native_decide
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
