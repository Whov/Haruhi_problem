import One490
namespace Zero492
open SuperpermLowerBounds Escape460 Literal485 LocalRows486 One490 Window489

theorem size_pos {n : Nat} {L : pieces} (h : S.IsWChain n L) (i : Nat)
    (hi : i < L.length) : 0 < size L i := by
  rw [size_valid _ hi]
  exact List.length_pos_of_ne_nil (h.pieces_ne _ (List.getElem_mem hi))

theorem width {n : Nat} (hn : 3 ≤ n) {L : pieces} (h : S.IsWChain n L) (i : Nat)
    (hi : i < L.length) : (entry L i).length = n := by
  obtain ⟨p,a,hp,he,_⟩ := row_piece hn h i hi
  rw [he]
  simp
  omega

theorem actual_zero_exit {n : Nat} (hn : 4 ≤ n) {L : pieces} (h : S.IsWChain n L)
    (i t : Nat) (hi : i+1 < L.length) (ht : t < 4)
    (full : size L i = n-1)
    (hstep : entry L (i+1) = step 0 t (entry L i)) :
    2 ≤ n-1-size L (i+1) := by
  have hw := width (by omega) h i (by omega)
  obtain ⟨x,p,y,z,a,hp⟩ := first_last_three (entry L i) (by omega)
  have hl := congrArg List.length hp
  rw [hw] at hl
  simp at hl
  have H := after_nonstandard_zero x p y z a (entry L) (size L)
    (indexed_noRot (by omega) h) i t ht hp (by omega) hstep (size_pos h _ hi)
  omega

theorem actual_zero_exit_after_E {n : Nat} (hn : 5 ≤ n) {L : pieces} (h : S.IsWChain n L)
    (i t : Nat) (hi : i+2 < L.length) (ht : t < 4)
    (full : size L i = n-1) (full1 : size L (i+1) = n-1)
    (hE : entry L (i+1) = E (entry L i))
    (hstep : entry L (i+2) = step 0 t (entry L (i+1))) :
    3 ≤ n-1-size L (i+2) := by
  have hw := width (by omega) h i (by omega)
  obtain ⟨x,q,b,z,a,hq⟩ := first_last_three (entry L i) (by omega)
  have hl := congrArg List.length hq
  rw [hw] at hl
  simp at hl
  have hne : q ≠ [] := by intro hh; simp [hh] at hl; omega
  obtain ⟨y,p,hyp⟩ := List.exists_cons_of_ne_nil hne
  have hp : entry L i = (x :: y :: p ++ [b,z])++[a] := by rw [hq,hyp]
  have hlen := congrArg List.length hp
  rw [hw] at hlen
  simp at hlen
  have hmax := size_valid (i+2) hi
  have hle := h.size_le L[i+2] (List.getElem_mem hi)
  have hpos := size_pos h _ hi
  exact zero_with_leading_E x y p b z a (entry L) (size L)
    (indexed_noRot (by omega) h) i t (n-1-size L (i+2)) ht
    hp (by omega) (by omega) hE hstep hpos (by omega)

theorem zero_exit_forces_next {n : Nat} (hn : 4 ≤ n) {L : pieces} (h : S.IsWChain n L)
    (i t : Nat) (hi : i+2 < L.length) (ht : t < 4)
    (full : size L i = n-1)
    (hstep : entry L (i+1) = step 0 t (entry L i)) :
    ∃ d t', 2 ≤ d ∧ t' < 5 ∧ d = n-1-size L (i+1) ∧
      entry L (i+2) = step d t' (entry L (i+1)) := by
  obtain ⟨t',ht',he⟩ := indexed_step (by omega) h (i+1) hi
  exact ⟨_,t',actual_zero_exit hn h i t (by omega) ht full hstep,ht',rfl,he⟩

#print axioms actual_zero_exit
#print axioms actual_zero_exit_after_E
#print axioms zero_exit_forces_next
end Zero492
