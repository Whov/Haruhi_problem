import Coord560
namespace TaylorCycles560
open Chart558 Coord560

def long (g j : Nat) : Nat :=
  if j=0 then 1 else if j<g then 3*j+2 else if j=g then 2 else 3*(j-g)+1

def short (j : Nat) := 3*(j+1)

private theorem lo (g j : Nat) (h : 0<j ∧ j<g) : long g j = 3*j+2 := by
  unfold long
  rw [if_neg (by omega : j≠0),if_pos h.2]

private theorem hi (g j : Nat) (h : 0<j ∧ g<j) : long g j = 3*(j-g)+1 := by
  unfold long
  rw [if_neg (by omega : j≠0),if_neg (by omega : ¬j<g),if_neg (by omega : j≠g)]

private theorem core (n i : Nat) (h : 3≤i ∧ i+3≤n) : GF n i=i+3 := by
  unfold GF
  rw [if_neg (by omega : i≠0),if_neg (by omega : i≠1),if_neg (by omega : i≠2),if_pos h.2]

private theorem wrap (n i : Nat) (h : 3≤i ∧ i+2=n) : GF n i=2 := by
  unfold GF
  rw [if_neg (by omega : i≠0),if_neg (by omega : i≠1),if_neg (by omega : i≠2),
    if_neg (by omega : ¬i+3≤n),if_pos h.2]

private theorem near (n i : Nat) (h : 3≤i ∧ i+1=n) : GF n i=3 := by
  unfold GF
  rw [if_neg (by omega : i≠0),if_neg (by omega : i≠1),if_neg (by omega : i≠2),
    if_neg (by omega : ¬i+3≤n),if_neg (by omega : i+2≠n),if_pos h.2]

private theorem last (n i : Nat) (h : 3≤i ∧ i=n) : GF n i=1 := by
  unfold GF
  rw [if_neg (by omega : i≠0),if_neg (by omega : i≠1),if_neg (by omega : i≠2),
    if_neg (by omega : ¬i+3≤n),if_neg (by omega : i+2≠n),if_neg (by omega : i+1≠n)]

theorem long_next (g j : Nat) (hg : 3 ≤ g) (hj : j < 2*g+1) :
    GF (3*g+1) (long g j) = long g ((j+1)%(2*g+1)) := by
  rcases (show j=0 ∨ (1≤j ∧ j+1<g) ∨ j+1=g ∨ j=g ∨
    (g<j ∧ j<2*g) ∨ j=2*g by omega) with h|h|h|h|h|h
  · subst j
    have hmod : 1%(2*g+1)=1 := Nat.mod_eq_of_lt (by omega)
    simp [hmod,long,GF,show 1<g by omega]
  · rw [Nat.mod_eq_of_lt (by omega : j+1<2*g+1),lo _ _ (by omega),lo _ _ (by omega),core _ _ (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : j+1<2*g+1),lo _ _ (by omega),h,wrap _ _ (by omega)]
    simp [long,show g≠0 by omega]
  · subst j
    rw [Nat.mod_eq_of_lt (by omega : g+1<2*g+1),hi g (g+1) (by omega)]
    simp [long,GF,show g≠0 by omega]
  · rw [Nat.mod_eq_of_lt (by omega : j+1<2*g+1),hi _ _ (by omega),hi _ _ (by omega),core _ _ (by omega)]
    omega
  · subst j
    rw [Nat.mod_self,hi _ _ (by omega),last _ _ (by omega)]
    rfl

theorem short_next (g j : Nat) (hg : 3 ≤ g) (hj : j < g) :
    GF (3*g+1) (short j) = short ((j+1)%g) := by
  by_cases h : j+1<g
  · rw [Nat.mod_eq_of_lt h,core _ _ (by unfold short; omega)]
    unfold short
    omega
  · have he : j+1=g := by omega
    rw [he,Nat.mod_self,near _ _ (by unfold short; omega)]
    rfl

theorem walk (f e : Nat→Nat) (D s j : Nat) (hj : j<D)
    (step : ∀ t<D, f (e t)=e ((t+1)%D)) :
    pow f s (e j) = e ((j+s)%D) := by
  induction s with
  | zero => simpa [pow] using congrArg e (Nat.mod_eq_of_lt hj).symm
  | succ k ih =>
    rw [pow,ih,step _ (Nat.mod_lt _ (by omega))]
    rw [Nat.mod_add_mod]
    rfl

theorem long_walk (g j s : Nat) (hg : 3 ≤ g) (hj : j<2*g+1) :
    pow (GF (3*g+1)) s (long g j) = long g ((j+s)%(2*g+1)) :=
  walk _ _ _ _ _ hj (fun t ht => long_next g t hg ht)

theorem short_walk (g j s : Nat) (hg : 3 ≤ g) (hj : j<g) :
    pow (GF (3*g+1)) s (short j) = short ((j+s)%g) :=
  walk _ _ _ _ _ hj (fun t ht => short_next g t hg ht)

#print axioms long_walk
#print axioms short_walk
end TaylorCycles560
