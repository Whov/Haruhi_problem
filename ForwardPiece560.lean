import TaylorCycles560
namespace ForwardPiece560
open Chart558 Coord560 TaylorCycles560
set_option maxHeartbeats 3000000

theorem slot0 (g k : Nat) : pow (GF (3*g+1)) k 0=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow,ih]; rfl

theorem first (g : Nat) (hg : 3≤g) :
    pow (GF (3*g+1)) (g-1) 1 = 3*g-1 := by
  have z := long_walk g 0 (g-1) hg (by omega)
  rw [show long g 0=1 from rfl,Nat.zero_add,Nat.mod_eq_of_lt (by omega : g-1<2*g+1)] at z
  rw [z]
  simp only [long,if_neg (by omega : g-1≠0),if_pos (by omega : g-1<g)]
  omega

theorem second (g : Nat) (hg : 3≤g) :
    pow (GF (3*g+1)) (g-1) 2 = 3*g-2 := by
  have z := long_walk g g (g-1) hg (by omega)
  have hl : long g g=2 := by simp [long,show g≠0 by omega]
  rw [hl,Nat.mod_eq_of_lt (by omega : g+(g-1)<2*g+1)] at z
  rw [z]
  simp only [long,if_neg (by omega : g+(g-1)≠0),if_neg (by omega : ¬g+(g-1)<g),
    if_neg (by omega : g+(g-1)≠g)]
  omega

theorem mod2 (g j : Nat) (hg : 3≤g) (hj : 1≤j ∧ j<g) :
    pow (GF (3*g+1)) (g-1) (3*j+2) = if j=1 then 2 else 3*j-2 := by
  have z := long_walk g j (g-1) hg (by omega)
  have hl : long g j=3*j+2 := by simp [long,hj.2,show j≠0 by omega]
  rw [hl,Nat.mod_eq_of_lt (by omega : j+(g-1)<2*g+1)] at z
  rw [z]
  by_cases h : j=1
  · simp [h,long,show 1+(g-1)=g by omega,show g≠0 by omega]
  · simp only [h,if_false,long,if_neg (by omega : j+(g-1)≠0),
      if_neg (by omega : ¬j+(g-1)<g),if_neg (by omega : j+(g-1)≠g)]
    omega

theorem mod1 (g j : Nat) (hg : 3≤g) (hj : 1≤j ∧ j≤g) :
    pow (GF (3*g+1)) (g-1) (3*j+1) =
      if j=1 then 3*g+1 else if j=2 then 1 else 3*j-4 := by
  have z := long_walk g (g+j) (g-1) hg (by omega)
  have hl : long g (g+j)=3*j+1 := by
    simp only [long,if_neg (by omega : g+j≠0),if_neg (by omega : ¬g+j<g),
      if_neg (by omega : g+j≠g)]
    omega
  rw [hl] at z
  rw [z]
  by_cases h1 : j=1
  · have ht : (g+j+(g-1))%(2*g+1)=2*g := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [ht,h1]
    simp only [long,ite_true,if_neg (by omega : 2*g≠0),if_neg (by omega : ¬2*g<g),
      if_neg (by omega : 2*g≠g)]
    omega
  have sm : (g+j+(g-1))%(2*g+1)=j-2 := by
    rw [show g+j+(g-1) = (2*g+1)+(j-2) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : j-2<2*g+1)]
  rw [sm]
  by_cases h2 : j=2
  · subst j; rfl
  · simp only [h1,h2,if_false,long,if_neg (by omega : j-2≠0),if_pos (by omega : j-2<g)]
    omega

theorem mod0 (g j : Nat) (hg : 3≤g) (hj : 1≤j ∧ j≤g) :
    pow (GF (3*g+1)) (g-1) (3*j) = if j=1 then 3*g else 3*(j-1) := by
  have z := short_walk g (j-1) (g-1) hg (by omega)
  have hl : short (j-1)=3*j := by unfold short; omega
  rw [hl] at z
  rw [z]
  by_cases h : j=1
  · subst j
    rw [show 1-1+(g-1)=g-1 by omega,Nat.mod_eq_of_lt (by omega : g-1<g)]
    simp [short]
    omega
  · have he : (j-1+(g-1))%g=j-2 := by
      rw [show j-1+(g-1)=g+(j-2) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : j-2<g)]
    rw [he]
    simp [short,h]
    omega

#print axioms mod1
#print axioms mod2
#print axioms mod0
end ForwardPiece560
