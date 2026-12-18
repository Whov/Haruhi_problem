import Zero492
namespace Extra494
open SuperpermLowerBounds Escape460 Literal485 LocalRows486 One490 Window489 Zero492

theorem last_four (w : List α) (h : 5 ≤ w.length) :
    ∃ (p : List α) (b c z a : α), w = p++[b,c,z,a] := by
  obtain ⟨x,q,c,z,a,hq⟩ := first_last_three w (by omega)
  have hl := congrArg List.length hq
  simp at hl
  have hne : q ≠ [] := by intro hh; simp [hh] at hl; omega
  let p := q.dropLast
  let b := q.getLast hne
  have eq : p ++ [b] = q := List.dropLast_append_getLast hne
  refine ⟨x::p,b,c,z,a,?_⟩
  rw [hq]
  conv_lhs => arg 1; arg 1; arg 2; rw [← eq]
  simp [List.append_assoc]

theorem actual_no_extra_after24 {n : Nat} (hn : 6 ≤ n) {L : pieces}
    (h : S.IsWChain n L) (i m : Nat) (hi : i+1+m < L.length)
    (seam0 : entry L (i+1) = step 2 4 (entry L i))
    (sweep : ∀ j < m, entry L (i+1+j+1) = E (entry L (i+1+j)))
    (ending : size L (i+1+m) = n-3) :
    m < n-3 := by
  have hw := width (by omega) h i (by omega)
  obtain ⟨p,b,c,z,a,hp⟩ := last_four (entry L i) (by omega)
  have hn' := congrArg List.length hp
  rw [hw] at hn'
  simp at hn'
  have hne := no_extra_after_deficit_two p b c z a (entry L) (size L)
    (noCross_of_noRot (indexed_noRot (by omega) h))
    n i m hn' hp (size_pos h i (by omega)) seam0 sweep ending hn
  have hcap := actual_zero_run_cap (by omega) h (i+1) m hi sweep
  omega

-- The cheap sweep cap and the endpoint test are insensitive to whatever
-- transitions preceded the first specified seam.
theorem no_extra_token_follower {n : Nat} (hn : 6 ≤ n) {L : pieces}
    (h : S.IsWChain n L) (i m : Nat) (hi : i+1+m < L.length)
    (seam0 : entry L (i+1) = step 2 4 (entry L i))
    (sweep : ∀ j < m, entry L (i+1+j+1) = E (entry L (i+1+j))) :
    ¬ (m = n-3 ∧ n-1-size L (i+1+m) = 2) := by
  rintro ⟨hm,hd⟩
  have H := actual_no_extra_after24 hn h i m hi seam0 sweep (by omega)
  omega

#print axioms actual_no_extra_after24
#print axioms no_extra_token_follower
end Extra494
