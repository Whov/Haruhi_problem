import Extra494

namespace Stream495
open Window489 Literal485 SuperpermLowerBounds

def deficit (n : Nat) (L : pieces) (i : Nat) := n-1-size L i

noncomputable def raw {n : Nat} {L : pieces} (hk : 3 ≤ n) (h : S.IsWChain n L) :
    List (Nat × Nat) :=
  List.ofFn (fun i : Fin (L.length-1) =>
    (deficit n L i, Classical.choose (indexed_step hk h i (by omega))))

@[simp] theorem raw_length {n : Nat} {L : pieces} (hk : 3 ≤ n) (h : S.IsWChain n L) :
    (raw hk h).length = L.length-1 := by simp [raw]

theorem raw_get {n : Nat} {L : pieces} (hk : 3 ≤ n) (h : S.IsWChain n L)
    (i : Nat) (hi : i < (raw hk h).length) :
    let dt := (raw hk h)[i]
    dt.1 = deficit n L i ∧ dt.2 < 5 ∧
      entry L (i+1) = step dt.1 dt.2 (entry L i) := by
  have hil : i+1 < L.length := by simpa using (show i+1 < L.length by
    rw [raw_length] at hi; omega)
  have hw := Classical.choose_spec (indexed_step hk h i hil)
  simpa [raw,deficit] using And.intro (rfl : deficit n L i = deficit n L i) hw

theorem deficit_account {n : Nat} {L : pieces} (hk : 3 ≤ n) (h : S.IsWChain n L)
    (hne : L ≠ []) :
    (raw hk h).map Prod.fst ++ [deficit n L (L.length-1)] = S.wdef n L := by
  have hl := List.length_pos_of_ne_nil hne
  apply List.ext_getElem
  · simp [S.wdef]
    omega
  · intro i hi hj
    have hiL : i < L.length := by simpa [S.wdef] using hj
    simp only [S.wdef,List.getElem_map]
    by_cases hlt : i < (raw hk h).length
    · rw [List.getElem_append_left (by simpa using hlt),List.getElem_map,
        (raw_get hk h i hlt).1,deficit,size_valid i hiL]
    · have he : i = L.length-1 := by rw [raw_length] at hlt; omega
      rw [List.getElem_append_right (by simpa using hlt)]
      simp only [List.length_map,raw_length]
      have hd : i - (L.length-1) = 0 := by omega
      simp only [hd,List.getElem_cons_zero]
      rw [← he,deficit,size_valid i hiL]

-- Any displayed macro, even within a longer stream, is linked back
-- to the corresponding interval of entries.
theorem sweep_at {n : Nat} {L : pieces} (hk : 3 ≤ n) (h : S.IsWChain n L)
    (left right : List (Nat × Nat)) (m d t : Nat)
    (cut : raw hk h = left ++ List.replicate m (0,4) ++ (d,t)::right) :
    (∀ j < m, entry L (left.length+j+1) = E (entry L (left.length+j))) ∧
      d = deficit n L (left.length+m) ∧ t < 5 ∧
      entry L (left.length+m+1) = step d t (entry L (left.length+m)) := by
  have hc := congrArg List.length cut
  simp at hc
  constructor
  · intro j hj
    have hp : left.length+j < (raw hk h).length := by rw [raw_length]; omega
    have he : (raw hk h)[left.length+j] = (0,4) := by
      have hl : left.length ≤ left.length+j := by omega
      have hrep : j < (List.replicate m (0,4)).length := by simpa using hj
      have hp' : left.length+j < (left ++ (List.replicate m (0,4) ++ (d,t)::right)).length := by simp; omega
      have z : (left ++ (List.replicate m (0,4) ++ (d,t)::right))[left.length+j]'hp' = (0,4) := by
        rw [List.getElem_append_right hl]
        simp only [Nat.add_sub_cancel_left]
        rw [List.getElem_append_left hrep]
        simp
      simpa only [cut,List.append_assoc] using z
    have hr := (raw_get hk h _ hp).2.2
    rw [he] at hr
    exact hr
  · have hp : left.length+m < (raw hk h).length := by rw [raw_length]; omega
    have he : (raw hk h)[left.length+m] = (d,t) := by
      have hl : (left ++ List.replicate m (0,4)).length ≤ left.length+m := by simp
      have hp' : left.length+m < ((left ++ List.replicate m (0,4)) ++ (d,t)::right).length := by simp
      have z : ((left ++ List.replicate m (0,4)) ++ (d,t)::right)[left.length+m]'hp' = (d,t) := by
        rw [List.getElem_append_right hl]
        simp
      simpa only [cut, ← List.append_assoc] using z
    have hr := raw_get hk h _ hp
    dsimp at hr
    rw [he] at hr
    exact hr

#print axioms raw_get
#print axioms deficit_account
#print axioms sweep_at
end Stream495
