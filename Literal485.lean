import Cuts484
namespace Literal485
open Escape460 CompleteEscape461

-- A literal row is given before a weight-three seam. The held element
-- is its last entry; it is not assumed fixed at arbitrary seams.
def step (d t : Nat) (w : List α) : List α :=
  match w.getLast? with
  | none => []
  | some a => move w.dropLast a d t

def E (w : List α) : List α := step 0 4 w

theorem step_split (p : List α) (a : α) (d t : Nat) :
    step d t (p++[a]) = move p a d t := by
  simp [step]

theorem E_iterate (p : List α) (b a : α) (hp : p ≠ []) (j : ℕ) :
    E^[j] (p++[b,a]) = p.rotate j ++ [b,a] := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    unfold E
    rw [show p.rotate j ++ [b,a] = (p.rotate j ++ [b]) ++ [a] by simp [List.append_assoc]]
    exact (step_split _ _ _ _).trans (zeroSweep_step p b a j hp)

-- Both j = 0 and j = |p| occur as full piece entries when at
-- least |p| consecutive E seams are present, even at a far endpoint.
theorem bounded_zeros (p : List α) (b a : α) (hp : p ≠ []) (m : ℕ)
    (h : Set.InjOn (fun j => E^[j] (p++[b,a])) (Set.Iic m)) : m < p.length := by
  by_contra! hn
  have he := E_iterate p b a hp p.length
  rw [List.rotate_length] at he
  have hj := h (show 0 ≤ m by omega) hn (by simpa using he.symm)
  exact hp (List.length_eq_zero_iff.mp hj.symm)

theorem seam24 (p : List α) (b c z a : α) :
    step 2 4 (p++[b,c,z,a]) = (z::p++[c])++[b,a] := by
  rw [show p++[b,c,z,a] = (p++[b,c,z])++[a] by simp [List.append_assoc]]
  rw [step_split,deficitTwo_move]
  simp [seam,List.append_assoc]

-- The next sweep reaches a piece whose internal offset two equals
-- the entry of the initial deficit-two piece.
theorem collision_after24 (p : List α) (b c z a : α) :
    p++[b,c,z,a] =
      atOffset ((E^[p.length+1] (step 2 4 (p++[b,c,z,a]))).dropLast)
        a 2 := by
  rw [seam24,E_iterate _ _ _ (by simp)]
  simp only [show ∀ w : List α, w ++ [b,a] = (w ++ [b]) ++ [a] by
    intro w; simp [List.append_assoc], List.dropLast_append_cons,List.dropLast_singleton,List.append_nil]
  simp [atOffset,List.append_assoc]

-- Model the offsets actually present in each full piece. Two indices
-- label different pieces, even when a seam changes the held element.
def atRow (w : List α) (j : Nat) : List α :=
  match w.getLast? with
  | none => []
  | some a => atOffset w.dropLast a j

theorem atRow_last (p : List α) (a : α) (j : Nat) :
    atRow (p++[a]) j = atOffset p a j := by simp [atRow]

def NoCross (get : Nat → List α) (len : Nat → Nat) : Prop :=
  ∀ i j u v, i < j → u < len i → v < len j →
    atRow (get i) u ≠ atRow (get j) v

theorem shift {get : Nat → List α} {len : Nat → Nat} (h : NoCross get len) (k : Nat) :
    NoCross (fun i => get (k+i)) (fun i => len (k+i)) := by
  intro i j u v hi hu hv
  exact h (k+i) (k+j) u v (by omega) hu hv

theorem sweep_trace (get : Nat → List α) (k m : Nat)
    (h : ∀ j < m, get (k+j+1) = E (get (k+j))) :
    ∀ j ≤ m, get (k+j) = E^[j] (get k) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    rw [Nat.add_succ,h j (by omega),ih (by omega),Function.iterate_succ_apply']

theorem reject_long_after24 (p : List α) (b c z a : α) (m : Nat)
    (get : Nat → List α) (len : Nat → Nat) (h : NoCross get len)
    (first : get 0 = p++[b,c,z,a]) (hfirst : 0 < len 0)
    (sweep : ∀ j ≤ m, get (j+1) = E^[j] (step 2 4 (p++[b,c,z,a])))
    (internal : p.length+1 ≤ m → 2 < len (p.length+2)) :
    m < p.length+1 := by
  by_contra! hm
  have hget : get (p.length+2) =
      ((z::p++[c]).rotate (p.length+1) ++ [b]) ++ [a] := by
    have hs := sweep (p.length+1) hm
    rw [show p.length+1+1 = p.length+2 by omega,seam24,
      E_iterate _ _ _ (by simp)] at hs
    exact hs.trans (by simp [List.append_assoc])
  apply h 0 (p.length+2) 0 2 (by omega) hfirst (internal hm)
  rw [first,hget,show p++[b,c,z,a] = (p++[b,c,z])++[a] by simp [List.append_assoc],
    atRow_last, atRow_last]
  exact reject_overfull p b c z a

theorem no_extra_after_deficit_two (p : List α) (b c z a : α)
    (get : Nat → List α) (len : Nat → Nat) (h : NoCross get len)
    (n k m : Nat) (hw : n = p.length+4)
    (first : get k = p++[b,c,z,a]) (hfirst : 0 < len k)
    (move0 : get (k+1) = step 2 4 (get k))
    (sweep : ∀ j < m, get (k+1+j+1) = E (get (k+1+j)))
    (final : len (k+1+m) = n-3) (hn : 6 ≤ n) : m ≠ n-3 := by
  intro hm
  have htrace := sweep_trace get (k+1) m sweep
  have h' := reject_long_after24 p b c z a m
    (fun j => get (k+j)) (fun j => len (k+j)) (shift h k)
    (by simpa) (by simpa)
    (fun j hj => by simpa only [← Nat.add_assoc, Nat.add_comm j 1, move0, first] using htrace j hj)
    (fun _ => by
      have he : k+(p.length+2) = k+1+m := by omega
      rw [he,final]
      omega)
  omega

theorem zero_repeat_in_rows (p : List α) (b a : α) (get : Nat → List α) (len : Nat → Nat)
    (h : NoCross get len) (k m n : Nat) (hn : n = p.length+2) (hn' : 3 ≤ n)
    (first : get k = p++[b,a])
    (sweep : ∀ j < m, get (k+j+1) = E (get (k+j)))
    (positive : ∀ j ≤ m, 0 < len (k+j)) : m ≤ n-3 := by
  by_contra! hm
  have hpn : p ≠ [] := by
    intro he
    simp [he] at hn
    omega
  have hj : p.length ≤ m := by omega
  have htrace := sweep_trace get k m sweep p.length hj
  rw [first, E_iterate p b a hpn, List.rotate_length] at htrace
  have heq : get (k+p.length) = get k := htrace.trans first.symm
  exact h k (k+p.length) 0 0 (by omega)
    (by simpa using positive 0 (by omega)) (positive _ hj) (congrArg (fun w => atRow w 0) heq.symm)

#print axioms zero_repeat_in_rows
#print axioms no_extra_after_deficit_two
#print axioms bounded_zeros
#print axioms collision_after24
#print axioms reject_long_after24
end Literal485
