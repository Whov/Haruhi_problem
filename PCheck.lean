import PClose
import PCloseC
import PFast

/-! The computed check of one start, and its meaning. -/
namespace Priced
open CoverToChains CoverToChains.Concrete CoverToChains.Concrete.Replay
open Replay8 S8Blue.Words SuperpermLowerBounds Hunter PreimageChain IntervalBound PricedBridge
open W (vertexCode)

def packF : Pack := packOf netF bk.words.size

/-- Facts about the block numbers and the tables, computed once. -/
def numbersOK : Bool :=
  (packOK netF packF bk.words.size && (decide (0 < bk.words.size) && netF.suc.toList.all fun i => decide (i < bk.words.size))) &&
  (  (words.all fun w => decide (number bc w < 5040) && number bc (rotate w 1) == number bc w) &&
  (words.filter fun w => w%16 == 1).map (number bc) == List.range 5040)

noncomputable def reps : List (Vtx 8) := vertices.filter fun v => vertexCode v % 16 == 1

section facts
variable (ok' : numbersOK = true)
include ok'

theorem pack_ok : packOK netF packF bk.words.size = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok').1).1

theorem suc_lt (i : Nat) : at' netF.suc i < bk.words.size := by
  have h := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok').1).2
  unfold at'
  split
  · next hi => exact of_decide_eq_true (List.all_eq_true.mp h.2 _ (by simp))
  · exact of_decide_eq_true h.1

theorem cls_lt (v : Vtx 8) : cls v < 5040 := by
  have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok').2).1 _ (vocab v)
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp this).1

theorem cls_rot {v w : Vtx 8} (h : (v : List ℕ) ~r (w : List ℕ)) : cls v = cls w := by
  obtain ⟨n,hn⟩ := h
  have step : ∀ (i : Nat) (u : Vtx 8), cls ⟨u.val.rotate i, isPermWord_rotate u.property i⟩ = cls u := by
    intro i u
    induction i with
    | zero => congr 1; exact Subtype.ext (List.rotate_zero _)
    | succ i ih =>
      rw [← ih]
      have := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok').2).1 _
        (vocab ⟨u.val.rotate i, isPermWord_rotate u.property i⟩)
      have e := eq_of_beq (Bool.and_eq_true_iff.mp this).2
      rw [W.rotate_ok _ (by decide)] at e
      unfold cls
      rw [← e]
      congr 1
      change Cut40.digits _ = Cut40.digits _
      rw [List.rotate_rotate]
  rw [← step n v]
  congr 1
  exact Subtype.ext hn

theorem reps_cls : reps.map cls = List.range 5040 := by
  have := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok').2).2
  rw [← this]
  unfold reps words
  rw [List.filter_map, List.map_map]
  rfl

theorem reps_len : reps.length = 5040 := by
  have := congrArg List.length (reps_cls ok')
  simpa using this

theorem reps_apart : reps.Pairwise apart := by
  have n : (reps.map cls).Nodup := by rw [reps_cls ok']; exact List.nodup_range
  unfold List.Nodup at n
  rw [List.pairwise_map] at n
  exact n.imp (fun h k => h (cls_rot ok' k))

theorem reps_cover (v : Vtx 8) : ∃ e ∈ reps, (v : List ℕ) ~r (e : List ℕ) := by
  have m : cls v ∈ reps.map cls := by rw [reps_cls ok']; exact List.mem_range.mpr (cls_lt ok' v)
  obtain ⟨e,he,h⟩ := List.mem_map.mp m
  refine ⟨e,he,?_⟩
  by_contra no
  exact cls_ne (v := v) (w := e) no (cls_lt ok' v) h.symm

theorem reps_sum (f : Nat → Int) : (reps.map fun v => f (cls v)).sum = ((List.range 5040).map f).sum := by
  rw [← reps_cls ok', List.map_map]; rfl

end facts

def fairAt (base κ : Int) (s : ByteArray) (i : Nat) : Bool := fairAtN netF base κ s i

/-- `q` chains, or at least `q` chains if `more`. `A₀, B₀` is the price of the last minimum. -/
def closed (q : Nat) (more : Bool) (A₀ B₀ : Int) (c : Cert) : Bool :=
  closedN netF netB packF bk.words.size q more A₀ B₀ c

/-- The rows as the certificate writes them. -/
noncomputable def enc (L : List R) : Trail := L.map fun x => (idx x.entry, x.len)

end Priced
