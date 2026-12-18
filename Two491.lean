import One490
namespace Two491
open Escape460 Literal485 LocalRows486

theorem other_two_after_E (x : α) (p : List α) (b c z a : α)
    (get : Nat → List α) (len : Nat → Nat) (h : NoRot get len)
    (k t : Nat) (ht : t < 4)
    (first : get k = (x :: p ++ [b,c,z]) ++ [a])
    (full : len k = p.length+4) (full1 : len (k+1) = p.length+2)
    (next : get (k+1) = E (get k))
    (next2 : get (k+2) = step 2 t (get (k+1)))
    (full2 : len (k+2) = p.length+4)
    (next3 : get (k+3) = E (get (k+2))) :
    len (k+3) ≤ p.length+1 := by
  have h1 : get (k+1) = ((p++[b])++[c,x,z])++[a] := by
    rw [next,first,E,step_split]
    rw [show x :: p ++ [b,c,z] = x :: (p ++ [b,c]) ++ [z] by simp [List.append_assoc]]
    rw [zero_move]
    simp [List.append_assoc]
  have h2 := next2
  rw [h1,step_split,deficitTwo_move] at h2
  interval_cases t
  · exfalso
    have hb : get (k+2) = ((z::(p++[b]))++[a,x])++[c] := by rw [h2]; simp [seam,List.append_assoc]
    apply h (k+1) (k+2) (p.length+1) (p.length+3) 1 (by omega) (by omega) (by omega)
    rw [h1,hb,atRow_last,atRow_last]
    simpa using mode0 (p++[b]) c x z a
  · exfalso
    have hb : get (k+2) = (z::p++[b,c,a])++[x] := by rw [h2]; simp [seam,List.append_assoc]
    apply h k (k+2) (p.length+3) 1 2 (by omega) (by omega) (by omega)
    rw [first,hb,atRow_last,atRow_last]
    exact mode1 x p b c z a
  · exfalso
    have hb : get (k+2) = ((z::(p++[b]))++[c,x])++[a] := by rw [h2]; simp [seam,List.append_assoc]
    apply h (k+1) (k+2) 0 1 0 (by omega) (by omega) (by omega)
    rw [h1,hb,atRow_last,atRow_last]
    simpa using mode2 (p++[b]) c x z a
  · by_contra! hv
    have hb : get (k+2) = (z :: (p++[b,x]) ++ [a])++[c] := by rw [h2]; simp [seam,List.append_assoc]
    have hc : get (k+3) = ((p++[b])++[x,z,a])++[c] := by
      rw [next3,hb,E,step_split,zero_move]
      simp [List.append_assoc]
    apply h (k+1) (k+3) 0 (p.length+1) (p.length+2) (by omega) (by omega) hv
    rw [h1,hc,atRow_last,atRow_last]
    have he := cut (p++[b]) [x,z,a] c
    have hf := List.rotate_append_length_eq (p++[b,c]) [x,z,a]
    simp only [List.length_append,List.length_cons,List.length_nil, Nat.reduceAdd] at he hf
    rw [he]
    simp only [atOffset,List.rotate_zero]
    simpa [List.append_assoc] using hf

open One490 Window489 SuperpermLowerBounds

theorem actual_two_after_E {n : Nat} (hn : 5 ≤ n) {L : pieces} (h : S.IsWChain n L)
    (i t : Nat) (hi : i+3 < L.length) (ht : t < 4)
    (full : size L i = n-1) (full1 : size L (i+1) = n-3)
    (full2 : size L (i+2) = n-1)
    (hE : entry L (i+1) = E (entry L i))
    (hstep : entry L (i+2) = step 2 t (entry L (i+1)))
    (hE' : entry L (i+3) = E (entry L (i+2))) :
    3 ≤ n-1-size L (i+3) := by
  obtain ⟨p0,a0,hp0,he,_⟩ := row_piece (by omega) h i (by omega)
  have hw : (entry L i).length = n := by rw [he]; simp; omega
  obtain ⟨x,q,c,z,a,hq⟩ := first_last_three (entry L i) (by omega)
  have qlen := congrArg List.length hq
  rw [hw] at qlen
  simp at qlen
  have hne : q ≠ [] := by intro hh; simp [hh] at qlen; omega
  let p := q.dropLast
  let b := q.getLast hne
  have eq : p ++ [b] = q := List.dropLast_append_getLast hne
  have htlen := congrArg List.length eq
  simp at htlen
  have hh : entry L i = (x :: p ++ [b,c,z])++[a] := by
    rw [hq]
    conv_lhs => arg 1; arg 1; arg 2; rw [← eq]
    simp [List.append_assoc]
  have H := other_two_after_E x p b c z a (entry L) (size L)
    (indexed_noRot (by omega) h) i t ht hh (by omega) (by omega) hE hstep (by omega) hE'
  have hpos : 0 < size L (i+3) := by
    rw [size_valid _ hi]
    exact List.length_pos_of_ne_nil (h.pieces_ne _ (List.getElem_mem hi))
  omega

#print axioms actual_two_after_E
#print axioms other_two_after_E
end Two491
