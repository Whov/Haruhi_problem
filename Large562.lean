import DeckIndex560
namespace Large562
open CycleArithmetic560 DeckIndex560
set_option maxHeartbeats 2000000

private theorem early (h j : Nat) (hj : 0<j ∧ j≤6*h) :
    largeDeck h j=3*(j+1) := by
  simp only [largeDeck,if_neg (by omega : j≠0),if_pos hj.2]
private theorem hinge (h : Nat) : largeDeck h (6*h+1)=3 := by
  simp only [largeDeck,if_neg (by omega : 6*h+1≠0),if_neg (by omega : ¬6*h+1≤6*h),if_pos rfl,ite_true]
private theorem slab (h j : Nat) (hj : 6*h+2≤j ∧ j<14*h+2) :
    largeDeck h j=9*((j-(6*h+2))/4)+delta ((j-(6*h+2))%4) := by
  simp only [largeDeck,if_neg (by omega : j≠0),if_neg (by omega : ¬j≤6*h),
    if_neg (by omega : j≠6*h+1),if_pos hj.2]
private theorem tail (h : Nat) : largeDeck h (14*h+2)=2 := by
  simp only [largeDeck,if_neg (by omega : 14*h+2≠0),if_neg (by omega : ¬14*h+2≤6*h),
    if_neg (by omega : 14*h+2≠6*h+1),if_neg (by omega : ¬14*h+2<14*h+2)]
private theorem base (h : Nat) : largeDeck h 0=1 := rfl

private theorem wrap (h i : Nat) (hh : 1≤h) (hi : 18*h+2≤i) :
    CycleMap560.B (18*h+4) i=i-(18*h) := by
  unfold CycleMap560.B
  rw [if_neg (by omega : i≠0),if_neg (by omega : i≠1),if_neg (by omega : i≠2),
    if_neg (by omega : i≠3),if_pos (by omega : 18*h+4-2≤i)]
  omega

private theorem interior (h i : Nat) (hi : 4≤i ∧ i<18*h+2) :
    CycleMap560.B (18*h+4) i =
      i+(if i%9=0 then 3 else if i%9=1 then 1 else if i%9=2 then 3
      else if i%9=3 then 3 else if i%9=4 then 4 else if i%9=5 then 2
      else if i%9=6 then 3 else if i%9=7 then 3 else 5) := by
  unfold CycleMap560.B
  rw [if_neg (by omega : i≠0),if_neg (by omega : i≠1),if_neg (by omega : i≠2),
      if_neg (by omega : i≠3),if_neg (by omega : ¬18*h+4-2≤i)]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem large_next (h j : Nat) (hh : 1≤h) (hj : j<M h) :
    CycleMap560.B (18*h+4) (largeDeck h j) = largeDeck h ((j+1)%M h) := by
  have hj' : j≤14*h+2 := by unfold M at hj; omega
  by_cases hjz : j=14*h+2
  · subst j
    rw [tail,show 14*h+2+1=M h from rfl,Nat.mod_self,base]
    rfl
  rw [Nat.mod_eq_of_lt (by unfold M; omega : j+1<M h)]
  rcases (show j=0 ∨ (1≤j ∧ j<6*h) ∨ j=6*h ∨ j=6*h+1 ∨ (6*h+2≤j ∧ j+1<14*h+2) ∨ j+1=14*h+2 by omega)
    with h0|he|hh0|hm|hs|ht
  · subst j
    rw [base,early h 1 (by omega)]
    rfl
  · rw [early h j (by omega),early h (j+1) (by omega),interior h _ (by omega)]
    have hm : (3*(j+1))%9=0 ∨ (3*(j+1))%9=3 ∨ (3*(j+1))%9=6 := by omega
    rcases hm with hr|hr|hr <;> simp [hr] <;> omega
  · subst j
    rw [early h _ (by omega),hinge,wrap h _ hh (by omega)]
    omega
  · subst j
    rw [hinge,slab h _ (by omega)]
    simp [CycleMap560.B,delta]
  · rw [slab h j (by omega),slab h (j+1) (by omega)]
    let k := j-(6*h+2)
    have e : j+1-(6*h+2)=k+1 := by dsimp [k]; omega
    have hk : k+1<8*h := by dsimp [k]; omega
    change CycleMap560.B (18*h+4) (9*(k/4)+delta (k%4)) =
      9*((j+1-(6*h+2))/4)+delta ((j+1-(6*h+2))%4)
    rw [e]
    rcases (show k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 by omega) with z|z|z|z
    · have zm : (k+1)%4=1 := by omega
      have zd : (k+1)/4=k/4 := by omega
      simp only [delta,z,zm,zd,ite_true,ite_false,show ¬(1:Nat)=0 by decide]
      have rr : (9*(k/4)+5)%9=5 := by omega
      rw [interior h _ (by omega),rr]; simp <;> omega
    · have zm : (k+1)%4=2 := by omega
      have zd : (k+1)/4=k/4 := by omega
      simp only [delta,z,zm,zd,ite_true,ite_false,show ¬(1:Nat)=0 by decide,show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide]
      have rr : (9*(k/4)+7)%9=7 := by omega
      rw [interior h _ (by omega),rr]; simp <;> omega
    · have zm : (k+1)%4=3 := by omega
      have zd : (k+1)/4=k/4 := by omega
      simp only [delta,z,zm,zd,ite_true,ite_false,show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide,
        show ¬(3:Nat)=0 by decide,show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide]
      have rr : (9*(k/4)+10)%9=1 := by omega
      rw [interior h _ (by omega),rr]; simp <;> omega
    · have zm : (k+1)%4=0 := by omega
      have zd : (k+1)/4=k/4+1 := by omega
      simp only [delta,z,zm,zd,ite_true,ite_false,show ¬(3:Nat)=0 by decide,show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide]
      have rr : (9*(k/4)+11)%9=2 := by omega
      rw [interior h _ (by omega),rr]; simp <;> omega
  · rw [slab h j (by omega),ht,tail]
    have hd : (j-(6*h+2))/4=2*h-1 := by omega
    have hm : (j-(6*h+2))%4=3 := by omega
    rw [hd,hm]
    have e1 : 9*(2*h-1)+delta 3=18*h+2 := by simp [delta]; omega
    rw [e1,wrap h _ hh (by omega)]
    omega
#print axioms large_next
end Large562
