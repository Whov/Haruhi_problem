import ForwardPiece560
namespace AMap560
open Chart558 Coord560

def F (g i : Nat) :=
  if i=0 then 0 else if i=1 then 3*g-1 else if i=2 then 3*g-2 else if i=3 then 3*g
  else if i=4 then 3*g+1 else if i=5 then 2 else if i=7 then 1
  else if i%3=0 then i-3 else if i%3=1 then i-5 else i-4

theorem pow_form (g i : Nat) (hg : 3≤g) (hi : i≤3*g+1) :
    pow (GF (3*g+1)) (g-1) i = F g i := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=7 ∨
      (6≤i ∧ i≠7) by omega) with h|h|h|h|h|h|h|h
  · subst i; exact ForwardPiece560.slot0 _ _
  · subst i; exact ForwardPiece560.first _ hg
  · subst i; exact ForwardPiece560.second _ hg
  · subst i; exact ForwardPiece560.mod0 g 1 hg (by omega)
  · subst i; exact ForwardPiece560.mod1 g 1 hg (by omega)
  · subst i; exact ForwardPiece560.mod2 g 1 hg (by omega)
  · subst i; exact ForwardPiece560.mod1 g 2 hg (by omega)
  have small : i≠0 ∧ i≠1 ∧ i≠2 ∧ i≠3 ∧ i≠4 ∧ i≠5 ∧ i≠7 := by omega
  simp only [F,if_neg small.1,if_neg small.2.1,if_neg small.2.2.1,if_neg small.2.2.2.1,
    if_neg small.2.2.2.2.1,if_neg small.2.2.2.2.2.1,if_neg small.2.2.2.2.2.2]
  rcases (show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega) with m|m|m
  · rw [if_pos m]
    have e : i=3*(i/3) := by omega
    rw [congrArg (pow (GF (3*g+1)) (g-1)) e]
    have hh := ForwardPiece560.mod0 g (i/3) hg (by omega)
    rw [if_neg (by omega : i/3≠1)] at hh
    rw [hh]
    omega
  · rw [if_neg (by omega : i%3≠0),if_pos m]
    have e : i=3*(i/3)+1 := by omega
    rw [congrArg (pow (GF (3*g+1)) (g-1)) e]
    have hh := ForwardPiece560.mod1 g (i/3) hg (by omega)
    rw [if_neg (by omega : i/3≠1),if_neg (by omega : i/3≠2)] at hh
    rw [hh]
    omega
  · rw [if_neg (by omega : i%3≠0),if_neg (by omega : i%3≠1)]
    have e : i=3*(i/3)+2 := by omega
    rw [congrArg (pow (GF (3*g+1)) (g-1)) e]
    have hh := ForwardPiece560.mod2 g (i/3) hg (by omega)
    rw [if_neg (by omega : i/3≠1)] at hh
    rw [hh]
    omega

#print axioms pow_form
end AMap560
