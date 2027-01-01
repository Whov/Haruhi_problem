import Cover
/-! The check of the list of paths in several parts: a place `p` may be left out and checked by itself. -/
namespace N7
set_option exponentiation.threshold 40000
set_option linter.deprecated false

/-- the check `covR` at the end of the path `p` -/
noncomputable def covAt (b T : Nat) : Nat → List Nat → List (List Nat × Nat) → Nat → Nat → Nat → Bool
  | n, [], L, U, u, y => covR b T n L U u y
  | 0, _::_, _, _, _, _ => false
  | n+1, j::t, L, U, u, y =>
    ev (Nat.div j 6) fun k => ev (Nat.mod j 6) fun e => ev (NF.sc y k) fun x => ev (mk (NF.bl x) e) fun m =>
      pick' j L fun L => ev (Nat.add U m) fun U => ev (Nat.sub (Nat.add u 50) (Nat.mul b (Nat.sub 5 e))) fun u => ev (NF.ls x e) fun y =>
        covAt b T n t L U u y

theorem marks_cut (L : List (List Nat × Nat)) (j : Nat) (t : List Nat) (m : Nat) : marks (L ++ [(j::t,m)]) = marks L := by
  simp [marks, List.foldr_append]

theorem pickM_cut (L : List (List Nat × Nat)) (i j : Nat) (t : List Nat) (m : Nat) :
    pickM i (L ++ [(j::t,m)]) = pickM i L ++ (if Nat.beq i j then [(t,m)] else []) := by
  unfold pickM
  rw [List.filterMap_append]
  congr 1
  cases h : Nat.beq i j with
  | false => exact List.filterMap_cons_none (by show (if Nat.beq i j = true then some (t,m) else none) = none; rw [h]; rfl)
  | true => exact List.filterMap_cons_some (b := (t,m)) (by show (if Nat.beq i j = true then some (t,m) else none) = some (t,m); rw [h]; rfl)

theorem all_mono {f g : Nat → Bool} {n : Nat} (h : ∀ i, f i = true → g i = true) (a : all f n = true) : all g n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a : and (f n) (all f n) = true := a
    obtain ⟨a1,a2⟩ := and_t.mp a
    exact and_t.mpr ⟨h _ a1, ih a2⟩

theorem cut {b T m : Nat} (p : List Nat) (n : Nat) (L : List (List Nat × Nat)) (U u y : Nat)
    (h : covM b T n (L ++ [(p,m)]) U u y = true) (a : covAt b T n p L U u y = true) : covM b T n L U u y = true := by
  induction p generalizing n L U u y with
  | nil => 
    have a : covR b T n L U u y = true := by cases n <;> exact a
    rw [covR_eq] at a; exact a
  | cons j t ih =>
    cases n with
    | zero => cases a
    | succ n =>
      unfold covM at h ⊢
      unfold covAt at a
      simp only [ev_eq, pick'_eq] at a h ⊢
      rw [marks_cut] at h
      obtain ⟨h1,h2⟩ := and_t.mp h
      refine and_t.mpr ⟨h1, all_mono ?_ h2⟩
      intro i hi
      rw [pickM_cut] at hi
      cases e : Nat.beq i j with
      | false => rw [e] at hi; simpa using hi
      | true =>
        have e' := Nat.eq_of_beq_eq_true e
        subst e'
        rw [e] at hi
        rcases or_t.mp hi with hi|hi
        · exact or_t.mpr (Or.inl hi)
        refine or_t.mpr (Or.inr ?_)
        rcases or_t.mp hi with hi|hi
        · exact or_t.mpr (Or.inl hi)
        refine or_t.mpr (Or.inr ?_)
        rcases or_t.mp hi with hi|hi
        · exact or_t.mpr (Or.inl hi)
        exact or_t.mpr (Or.inr (ih _ _ _ _ _ hi a))

noncomputable def covA (b T n : Nat) (p : List Nat) (L : List (List Nat × Nat)) : Bool :=
  ev (mk (NF.bl 0) 5) fun U => ev (NF.ls 0 5) fun y => covAt b T n p L U 50 y

theorem cutT {b T n m : Nat} {p : List Nat} {L : List (List Nat × Nat)} (h : covT b T n (L ++ [(p,m)]) = true) (a : covA b T n p L = true) :
    covT b T n L = true := by
  unfold covT at h ⊢
  unfold covA at a
  simp only [ev_eq] at a h ⊢
  exact cut p n L _ _ _ h a
end N7
