import Stream495
import Join471

namespace Trace500
open Stream495 Window489 Literal485 SuperpermLowerBounds Escape460 FixedHeld447
open Join471.Trace471 Join471.Piece471

theorem fourth (p : List Nat) (a d : Nat) (hp : 2 ≤ p.length) :
    step d 4 (p ++ [a]) = advance p d ++ [a] := by
  rw [step_split]
  change seam 4 (a :: rotateToSeam p d) = _
  rw [← seam4_held]
  have hq : 2 ≤ (rotateToSeam p d).length := by simpa [rotateToSeam] using hp
  generalize rotateToSeam p d = q at hq ⊢
  rcases q with _ | ⟨x,_|⟨y,ys⟩⟩ <;> first | rfl | simp at hq

theorem actual_piece {n : Nat} (hn : 3 ≤ n) {L : pieces} (h : S.IsWChain n L)
    (i : Nat) (hi : i < L.length) (p : List Nat) (a : Nat)
    (he : entry L i = p ++ [a]) (hl : p.length = n-1) :
    L[i] = piece p a (deficit n L i) := by
  obtain ⟨q,b,hq,hw,hh⟩ := row_piece hn h i hi
  rw [he] at hw
  have hqb : p = q := by simpa using congrArg List.dropLast hw
  subst q
  have hab : a = b := by simpa using congrArg List.getLast? hw
  subst b
  have hmax := h.size_le L[i] (List.getElem_mem hi)
  apply piece_exact
  · rw [deficit,size_valid i hi,hl]
    omega
  · intro j hj
    exact hh j hj

theorem actual_trace {n : Nat} (hn : 3 ≤ n) {L : pieces} (h : S.IsWChain n L)
    (ds : List Nat) (i : Nat) (p : List Nat) (a : Nat)
    (hl : p.length = n-1) (he : entry L i = p ++ [a])
    (hb : i+ds.length ≤ L.length)
    (hd : ∀ j (hj : j < ds.length), deficit n L (i+j) = ds[j])
    (hm : ∀ j, j+1 < ds.length →
      entry L (i+j+1) = step (deficit n L (i+j)) 4 (entry L (i+j))) :
    ((L.drop i).take ds.length).flatten = rows a p ds := by
  induction ds generalizing i p with
  | nil => simp [rows]
  | cons d ds ih =>
    have hi : i < L.length := by simp at hb; omega
    have hsz : deficit n L i = d := by exact hd 0 (by simp)
    have hx := actual_piece hn h i hi p a he hl
    rw [hsz] at hx
    rw [List.drop_eq_getElem_cons hi]
    simp only [List.length_cons,List.take_succ_cons,List.flatten_cons,rows,hx]
    congr 1
    by_cases hds : ds = []
    · simp [hds,rows]
    · have hlen := List.length_pos_of_ne_nil hds
      have hstep := hm 0 (by simp; omega)
      simp only [Nat.add_zero,he,hsz,fourth p a d (by omega)] at hstep
      apply ih (i+1) (advance p d) (by simpa [advance_length] using hl) hstep
      · simp at hb; omega
      · intro j hj
        have hj' : j+1 < (d::ds).length := by simp; omega
        simpa [Nat.add_assoc,Nat.add_comm 1 j] using hd (j+1) hj'
      · intro j hj
        have hj' : j+1+1 < (d::ds).length := by simp; omega
        simpa only [Nat.add_assoc,Nat.add_comm 1 j] using hm (j+1) hj'

theorem actual_trace_nodup {n : Nat} (hn : 3 ≤ n) {L : pieces} (h : S.IsWChain n L)
    (ds : List Nat) (i : Nat) (p : List Nat) (a : Nat)
    (hl : p.length = n-1) (he : entry L i = p ++ [a])
    (hb : i+ds.length ≤ L.length)
    (hd : ∀ j (hj : j < ds.length), deficit n L (i+j) = ds[j])
    (hm : ∀ j, j+1 < ds.length →
      entry L (i+j+1) = step (deficit n L (i+j)) 4 (entry L (i+j))) :
    (rows a p ds).Nodup := by
  rw [← actual_trace hn h ds i p a hl he hb hd hm]
  apply (((List.take_sublist _ _).trans (List.drop_sublist _ _)).flatten).nodup
  apply h.classes.imp
  intro x y hxy eq
  apply hxy
  subst y
  exact ⟨0,by simp⟩

#print axioms actual_trace
#print axioms actual_trace_nodup
end Trace500
