import Window489
namespace One490
open Escape460 CompleteEscape461 Deficit462 Literal485 LocalRows486

theorem one_with_leading_E (x : α) (p : List α) (b z a : α)
    (get : Nat → List α) (len : Nat → Nat) (h : NoRot get len)
    (k t : Nat) (ht : t < 5)
    (first : get k = (x :: p ++ [b,z]) ++ [a])
    (full : len k = p.length+3) (full1 : len (k+1) = p.length+2)
    (next : get (k+1) = E (get k))
    (next2 : get (k+2) = step 1 t (get (k+1)))
    (pos : 0 < len (k+2)) :
    t = 1 ∧ len (k+2) ≤ p.length+1 := by
  have h1 : get (k+1) = (p++[b,x,z])++[a] := by
    rw [next,first,E,step_split]
    rw [show x :: p ++ [b,z] = x :: (p ++ [b]) ++ [z] by simp [List.append_assoc]]
    rw [zero_move]
    simp [List.append_assoc]
  have h2 := next2
  rw [h1,step_split] at h2
  interval_cases t
  · exfalso
    have hb : get (k+2) = (p++[b,a,z])++[x] := by rw [h2,one_shapes]; simp [seam,List.append_assoc]
    apply h k (k+2) (p.length+2) 0 2 (by omega) (by omega) pos
    rw [first,hb,atRow_last,atRow_last]
    exact one0 x p b z a
  · refine ⟨rfl,?_⟩
    by_contra! hv
    have hb : get (k+2) = (p++[b,x,a])++[z] := by rw [h2,one_shapes]; simp [seam,List.append_assoc]
    apply h k (k+2) 1 (p.length+1) (p.length+2) (by omega) (by omega) hv
    rw [first,hb,atRow_last,atRow_last]
    exact one1 x p b z a
  · exfalso
    have hb : get (k+2) = get (k+1) := by rw [h2,one2,h1]; simp [List.append_assoc]
    apply h (k+1) (k+2) 0 0 0 (by omega) (by omega) pos
    simp [hb]
  · exfalso
    have hb : get (k+2) = (p++[b,z,a])++[x] := by rw [h2,one_shapes]; simp [seam,List.append_assoc]
    apply h k (k+2) 0 0 1 (by omega) (by omega) pos
    rw [first,hb,atRow_last,atRow_last]
    exact one3 x p b z a
  · exfalso
    have hb : get (k+2) = (p++[b,z,x])++[a] := by rw [h2,one_shapes]; simp [seam,List.append_assoc]
    apply h k (k+2) 1 0 0 (by omega) (by omega) pos
    rw [first,hb,atRow_last,atRow_last]
    simpa using one4 x p b z a

theorem first_last_three (w : List α) (h : 4 ≤ w.length) :
    ∃ (x : α) (p : List α) (b z a : α), w = (x :: p ++ [b,z])++[a] := by
  have h0 : w ≠ [] := by rintro rfl; simp at h
  let t := w.dropLast
  have ht : 3 ≤ t.length := by simp [t]; omega
  have h1 : t ≠ [] := by intro hz; simp [hz] at ht
  let u := t.dropLast
  have hu : 2 ≤ u.length := by simp [u]; omega
  have h2 : u ≠ [] := by intro hz; simp [hz] at hu
  let v := u.dropLast
  have hv : 1 ≤ v.length := by simp [v]; omega
  have h3 : v ≠ [] := by intro hz; simp [hz] at hv
  obtain ⟨x,p,hxp⟩ := List.exists_cons_of_ne_nil h3
  refine ⟨x,p,u.getLast h2,t.getLast h1,w.getLast h0,?_⟩
  have e0 : t ++ [w.getLast h0] = w := List.dropLast_append_getLast h0
  have e1 : u ++ [t.getLast h1] = t := List.dropLast_append_getLast h1
  have e2 : v ++ [u.getLast h2] = u := List.dropLast_append_getLast h2
  conv_lhs => rw [← e0]; arg 1; rw [← e1]; arg 1; rw [← e2,hxp]
  simp [List.append_assoc]

open Window489 SuperpermLowerBounds

theorem actual_one_after_E {n : Nat} (hn : 4 ≤ n) {L : pieces} (h : S.IsWChain n L)
    (i t : Nat) (hi : i+2 < L.length) (ht : t < 5)
    (full : size L i = n-1) (full1 : size L (i+1) = n-2)
    (hE : entry L (i+1) = E (entry L i))
    (hstep : entry L (i+2) = step 1 t (entry L (i+1))) :
    t = 1 ∧ 2 ≤ n-1-size L (i+2) := by
  obtain ⟨p,a,hp,he,_⟩ := row_piece (by omega) h i (by omega)
  have hw : (entry L i).length = n := by rw [he]; simp; omega
  obtain ⟨x,q,b,z,c,hq⟩ := first_last_three (entry L i) (by omega)
  have hlen := congrArg List.length hq
  rw [hw] at hlen
  simp at hlen
  have hpos : 0 < size L (i+2) := by
    rw [size_valid _ hi]
    exact List.length_pos_of_ne_nil (h.pieces_ne _ (List.getElem_mem hi))
  obtain ⟨ha,hb⟩ := one_with_leading_E x q b z c (entry L) (size L)
    (indexed_noRot (by omega) h) i t ht hq (by omega) (by omega) hE hstep hpos
  exact ⟨ha,by omega⟩

#print axioms actual_one_after_E

#print axioms one_with_leading_E
end One490
