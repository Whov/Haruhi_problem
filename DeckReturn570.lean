import General562
import Paired570
import Orbit570
namespace DeckReturn570
open Chart558 CycleArithmetic560 DeckIndex560 Cover562 Large562 General562
def n (h : Nat) := 18*h+4
def k (h : Nat) := period h-exp h-1
def Z (h i : Nat) := pow (CycleMap560.A (n h)) (k h) i

theorem k_small (h : Nat) (hh : 0<h) : k h = L h*(7*h-2) := by
  have e := e_small h
  have ht : M h=(7*h+5)+(7*h-2) := by unfold M; omega
  unfold k period
  rw [ht,Nat.mul_add]
  omega

theorem k_large (h : Nat) (hh : 0<h) : 2*k h+1=M h*(L h-2) := by
  have e := e_large h
  have ha : L h = (L h-2)+2 := by unfold L; omega
  have ep : M h*(L h+2)=period h+2*M h := by
    rw [Nat.mul_add, Nat.mul_comm (M h) (L h), Nat.mul_comm (M h) 2]
    rfl
  rw [ep] at e
  have hd : period h = M h*(L h-2)+2*M h := by
    unfold period
    calc
      L h*M h = ((L h-2)+2)*M h := congrArg (· * M h) ha
      _ = _ := by rw [Nat.add_mul,Nat.mul_comm (L h-2) (M h)]
  unfold k
  omega

private theorem small_prev (h j : Nat) (hh : 0<h) (hj : j<L h) :
    CycleMap560.A (n h) (pow (CycleMap560.B (n h)) 1 (smallDeck j)) = smallDeck j := by
  have hx := small_ok h j hj
  have r := CycleMap560.recovers_action (n h) (smallDeck j) (by unfold n;omega)
    (by unfold n;omega) hx.1
  rw [if_pos hx.2] at r
  exact r

private theorem large_prev (h j : Nat) (hh : 0<h) (hj : j<M h) :
    CycleMap560.A (n h) (pow (CycleMap560.B (n h)) 2 (largeDeck h j)) = largeDeck h j := by
  have hx := large_ok h j hh hj
  have r := CycleMap560.recovers_action (n h) (largeDeck h j) (by unfold n;omega)
    (by unfold n;omega) hx.1
  simpa only [hx.2,if_false,pow] using r

theorem small_fixed (h j : Nat) (hh : 0<h) (hj : j<L h) :
    Z h (smallDeck j)=smallDeck j := by
  unfold Z
  rw [k_small h hh]
  apply reduce_period _ (CycleMap560.B (n h)) smallDeck (L h) 1 _ _ (by unfold L;omega) hj
  · exact fun i hi => small_next h i hh hi
  · exact fun i hi => small_prev h i hh hi

theorem large_advance (h j : Nat) (hh : 0<h) (hj : j<M h) :
    Z h (largeDeck h j)=largeDeck h ((j+1)%M h) := by
  unfold Z
  rw [←large_next h j hh hj]
  apply reduce_exp _ (CycleMap560.B (n h)) (largeDeck h) (M h) 2 _ (L h-2) _
      (by unfold M;omega) (by unfold M;omega) hj
  · exact k_large h hh
  · exact fun i hi => large_next h i hh hi
  · exact fun i hi => large_prev h i hh hi

def ext (h j : Nat) := if j=M h then 8 else largeDeck h j
def changeLabel (h j : Nat) :=
  if j=1 then 6*h+2 else if j=6*h+2 then 1
  else if j=6*h+3 then M h else if j=M h then 6*h+3 else j
def advance (h j : Nat) := if j=M h then j else (j+1)%M h

theorem binAdvance (h j : Nat) (hh : 0<h) (hj : j≤M h) :
    Z h (ext h j)=ext h (advance h j) := by
  by_cases he : j=M h
  · have e : smallDeck 1=8 := by decide
    subst j
    simpa [ext,advance,e] using (small_fixed h 1 hh (by unfold L;omega))
  · have hp : (j+1)%M h<M h := Nat.mod_lt _ (by unfold M;omega)
    simpa [ext,advance,he,show (j+1)%M h≠M h by omega] using
      (large_advance h j hh (by omega))

theorem advance_label (h j : Nat) (hh : 0<h) (hj : j≤M h) :
    advance h (changeLabel h j)=Paired570.t h j := by
  unfold advance changeLabel Paired570.t Paired570.m M at *
  split <;> rename_i he <;> simp only [he,if_true,if_false] at *
  all_goals try rw [Nat.mod_eq_of_lt (by omega)]
  all_goals repeat' first | omega | split
  all_goals rw [Nat.mod_eq_of_lt (by omega)]

theorem label_coordinates (h j : Nat) (hh : 0<h) (hj : j≤M h) :
    Orbit570.D (ext h j)=ext h (changeLabel h j) := by
  by_cases h1 : j=1
  · subst j
    have a : largeDeck h 1=6 := by simp [largeDeck,show 1≤6*h by omega]
    have b : largeDeck h (6*h+2)=5 := by
      simp [largeDeck,delta,show 6*h+2≠0 by omega,show ¬6*h+2≤6*h by omega,
        show 6*h+2≠6*h+1 by omega,show 6*h+2<14*h+2 by omega]
    simp [ext,changeLabel,a,b,Orbit570.D,show 1≠M h by unfold M;omega,
      show 6*h+2≠M h by unfold M;omega]
  · by_cases h2 : j=6*h+2
    · subst j
      have a : largeDeck h 1=6 := by simp [largeDeck,show 1≤6*h by omega]
      have b : largeDeck h (6*h+2)=5 := by
        simp [largeDeck,delta,show 6*h+2≠0 by omega,show ¬6*h+2≤6*h by omega,
          show 6*h+2≠6*h+1 by omega,show 6*h+2<14*h+2 by omega]
      simp [ext,changeLabel,a,b,Orbit570.D,h1,show 1≠M h by unfold M;omega,
        show 6*h+2≠M h by unfold M;omega]
    · by_cases h3 : j=6*h+3
      · subst j
        have c : largeDeck h (6*h+3)=7 := by
          simp [largeDeck,delta,show 6*h+3≠0 by omega,show ¬6*h+3≤6*h by omega,
            show 6*h+3≠6*h+1 by omega,show 6*h+3<14*h+2 by omega,
            show 6*h+3-(6*h+2)=1 by omega]
        simp [ext,changeLabel,c,Orbit570.D,h1,h2,show 6*h+3≠M h by unfold M;omega]
      · by_cases hm : j=M h
        · subst j
          have c : largeDeck h (6*h+3)=7 := by
            simp [largeDeck,delta,show 6*h+3≠0 by omega,show ¬6*h+3≤6*h by omega,
              show 6*h+3≠6*h+1 by omega,show 6*h+3<14*h+2 by omega,
              show 6*h+3-(6*h+2)=1 by omega]
          simp [ext,changeLabel,c,Orbit570.D,h1,h2,h3,show 6*h+3≠M h by unfold M;omega]
        · simp only [changeLabel,h1,h2,h3,hm,if_false,ext]
          have q : largeDeck h j≠5 ∧ largeDeck h j≠6 ∧ largeDeck h j≠7 ∧ largeDeck h j≠8 := by
            unfold largeDeck delta
            repeat' first | omega | split | dsimp only
          simp [Orbit570.D,q.1,q.2.1,q.2.2.1,q.2.2.2]

theorem label_in_range (h j : Nat) (hh : 0<h) (hj : j≤M h) : changeLabel h j≤M h := by
  unfold changeLabel M at *
  repeat' first | omega | split

theorem paired_step (h j : Nat) (hh : 0<h) (hj : j≤M h) :
    Z h (Orbit570.D (ext h j))=ext h (Paired570.t h j) := by
  rw [label_coordinates h j hh hj,binAdvance h _ hh (label_in_range h j hh hj),
    advance_label h j hh hj]

theorem t_in_range (h j : Nat) (hh : 0<h) (hj : j≤M h) : Paired570.t h j≤M h := by
  rw [←advance_label h j hh hj]
  unfold advance
  split
  · omega
  · have h := Nat.mod_lt (changeLabel h j+1) (show 0<M h by unfold M;omega);omega

theorem paired_iter (h j q : Nat) (hh : 0<h) (hj : j≤M h) :
    pow (fun i => Z h (Orbit570.D i)) q (ext h j) = ext h (pow (Paired570.t h) q j) := by
  have ran (k : Nat) : pow (Paired570.t h) k j≤M h := by
    induction k with
    | zero => exact hj
    | succ k ih => exact t_in_range h _ hh ih
  induction q with
  | zero => rfl
  | succ q ih => rw [pow,ih,paired_step h _ hh (ran q),pow]

theorem mixed_return (h i : Nat) (hh : 0<h) (hi : i≤n h) :
    pow (fun j => Z h (Orbit570.D j)) (Paired570.ls h * Paired570.ll h) i=i := by
  by_cases hz : i=0
  · subst i
    have hz0 : Z h 0=0 := by
      unfold Z
      generalize k h=j
      induction j with
      | zero => rfl
      | succ j ih => rw [pow,ih];rfl
    generalize Paired570.ls h * Paired570.ll h=j
    induction j with
    | zero => rfl
    | succ j ih => rw [pow,ih,show Orbit570.D 0=0 by decide,hz0]
  by_cases sm : CycleMap560.small i
  · obtain ⟨j,hj,rfl⟩ := small_covers h i hi sm
    by_cases he : j=1
    · subst j
      have e : ext h (M h)=smallDeck 1 := by simp [ext,show smallDeck 1=8 by decide]
      rw [←e,paired_iter h _ _ hh (by omega),Paired570.explicit_return h _ hh (by exact Nat.le_refl _)]
    · have d : Orbit570.D (smallDeck j)=smallDeck j := by
        unfold Orbit570.D smallDeck
        repeat' first | omega | split
      generalize Paired570.ls h * Paired570.ll h=q
      induction q with
      | zero => rfl
      | succ q ih => rw [pow,ih,d,small_fixed h j hh hj]
  · obtain ⟨j,hj,rfl⟩ := large_covers h i hh (by omega) hi sm
    have e : ext h j=largeDeck h j := by simp [ext,show j≠M h by omega]
    rw [←e,paired_iter h _ _ hh (by omega),Paired570.explicit_return h _ hh (by exact Nat.le_of_lt hj)]

#print axioms mixed_return
end DeckReturn570
