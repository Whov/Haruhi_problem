import Literal485
namespace LocalRows486
open Escape460 CompleteEscape461 Literal485 Deficit462

-- The upstream windows exclude rotation-equivalent door rows.
-- Literal inequality of representatives alone would not suffice.
def NoRot (get : Nat → List α) (len : Nat → Nat) : Prop :=
  ∀ i j u v r, i < j → u < len i → v < len j →
    (atRow (get i) u).rotate r ≠ atRow (get j) v

theorem noCross_of_noRot {get : Nat → List α} {len : Nat → Nat}
    (h : NoRot get len) : NoCross get len := by
  intro i j u v hij hu hv
  simpa using h i j u v 0 hij hu hv

theorem after_nonstandard_zero (x : α) (p : List α) (y z a : α)
    (get : Nat → List α) (len : Nat → Nat) (h : NoRot get len)
    (k t : Nat) (ht : t < 4) (first : get k = (x :: p ++ [y,z]) ++ [a])
    (full : len k = p.length+3)
    (next : get (k+1) = step 0 t (get k))
    (pos : 0 < len (k+1)) :
    len (k+1) ≤ p.length+1 := by
  rw [first,step_split,zero_other_move] at next
  by_contra! large
  interval_cases t
  · apply h k (k+1) 0 (p.length+1) (p.length+3) (by omega) (by omega) large
    simp only [seam] at next
    have hb : get (k+1) = (p++[y,a,x])++[z] := by rw [next]; simp [List.append_assoc]
    rw [first,hb,atRow_last,atRow_last]
    simpa using hit0 x p y z a
  · apply h k (k+1) 0 0 1 (by omega) (by omega) pos
    simp only [seam] at next
    have hb : get (k+1) = (p++[y,z,a])++[x] := by rw [next]; simp [List.append_assoc]
    rw [first,hb,atRow_last,atRow_last]
    exact hit1 x p y z a
  · apply h k (k+1) 1 0 0 (by omega) (by omega) pos
    simp only [seam] at next
    have hb : get (k+1) = (p++[y,z,x])++[a] := by rw [next]; simp [List.append_assoc]
    rw [first,hb,atRow_last,atRow_last]
    simpa using hit2 x p y z a
  · apply h k (k+1) 1 (p.length+1) (p.length+2) (by omega) (by omega) large
    simp only [seam] at next
    have hb : get (k+1) = (p++[y,x,a])++[z] := by rw [next]; simp [List.append_assoc]
    rw [first,hb,atRow_last,atRow_last]
    exact hit3 x p y z a

theorem forced_after_nonstandard_zero (x : α) (p : List α) (y z a : α)
    (get : Nat → List α) (len : Nat → Nat) (h : NoRot get len)
    (k t d : Nat) (ht : t < 4) (first : get k = (x :: p ++ [y,z]) ++ [a])
    (full : len k = p.length+3)
    (next : get (k+1) = step 0 t (get k))
    (pos : 0 < len (k+1)) (length_next : len (k+1) = p.length+3-d) :
    2 ≤ d := by
  have := after_nonstandard_zero x p y z a get len h k t ht first full next pos
  omega

theorem zero_with_leading_E (x y : α) (p : List α) (b z a : α)
    (get : Nat → List α) (len : Nat → Nat) (h : NoRot get len)
    (k t d : Nat) (ht : t < 4)
    (first : get k = (x :: y :: p ++ [b,z]) ++ [a])
    (full : len k = p.length+4) (full1 : len (k+1) = p.length+4)
    (next : get (k+1) = E (get k))
    (next2 : get (k+2) = step 0 t (get (k+1)))
    (pos : 0 < len (k+2)) (length_next : len (k+2) = p.length+4-d) :
    3 ≤ d := by
  have h1 : get (k+1) = (y :: (p++[b]) ++ [x,z])++[a] := by
    rw [next,first,E,step_split]
    rw [show x :: y :: p ++ [b,z] = x :: (y :: p ++ [b]) ++ [z] by simp [List.append_assoc]]
    rw [zero_move]
    simp [List.append_assoc]
  have h2 := next2
  rw [h1,step_split,zero_other_move] at h2
  by_contra! hd
  have hv : p.length+1 < len (k+2) := by omega
  interval_cases t
  · have hb : get (k+2) = (p++[b,x,a,y])++[z] := by rw [h2]; simp [seam,List.append_assoc]
    apply h k (k+2) 1 (p.length+1) (p.length+3) (by omega) (by omega) hv
    rw [first,hb,atRow_last,atRow_last]
    exact zero0 x y p b z a
  · have hb : get (k+2) = ((p++[b])++[x,z,a])++[y] := by rw [h2]; simp [seam,List.append_assoc]
    apply h (k+1) (k+2) 0 0 1 (by omega) (by omega) pos
    rw [h1,hb,atRow_last,atRow_last]
    exact hit1 y (p++[b]) x z a
  · have hb : get (k+2) = ((p++[b])++[x,z,y])++[a] := by rw [h2]; simp [seam,List.append_assoc]
    apply h (k+1) (k+2) 1 0 0 (by omega) (by omega) pos
    rw [h1,hb,atRow_last,atRow_last]
    simpa using hit2 y (p++[b]) x z a
  · have hb : get (k+2) = (p++[b,x,y,a])++[z] := by rw [h2]; simp [seam,List.append_assoc]
    apply h k (k+2) 2 (p.length+1) (p.length+2) (by omega) (by omega) hv
    rw [first,hb,atRow_last,atRow_last]
    exact zero3 x y p b z a

#print axioms zero_with_leading_E
#print axioms after_nonstandard_zero
#print axioms forced_after_nonstandard_zero
#print axioms noCross_of_noRot
end LocalRows486
