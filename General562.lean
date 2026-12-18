import Chart558
import Cover562
namespace General562
open Chart558 CycleArithmetic560 DeckIndex560 Large562 Cover562

theorem shift_iter (F chart : Nat → Nat) (d s q j : Nat) (hj : j<d)
    (step : ∀ t<d, F (chart t)=chart ((t+s)%d)) :
    pow F q (chart j) = chart ((j+s*q)%d) := by
  induction q with
  | zero => simp [pow,Nat.mod_eq_of_lt hj]
  | succ q ih =>
    rw [pow,ih,step _ (Nat.mod_lt _ (by omega)),Nat.mod_add_mod,Nat.mul_succ]
    rw [Nat.add_assoc]

theorem reverse_step (A B chart : Nat → Nat) (d p j : Nat) (hp : p≤d) (hj : j<d)
    (step : ∀ t<d, B (chart t)=chart ((t+1)%d))
    (undo : ∀ t<d, A (pow B p (chart t))=chart t) :
    A (chart j)=chart ((j+(d-p))%d) := by
  let k := (j+(d-p))%d
  have hk : k<d := Nat.mod_lt _ (by omega)
  have e := undo k hk
  rw [shift_iter _ _ d 1 p k hk step,Nat.one_mul] at e
  have hj' : (k+p)%d=j := by
    dsimp [k]
    rw [Nat.mod_add_mod,show j+(d-p)+p=j+d by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  rwa [hj'] at e

theorem residue_flips (d p e k : Nat) (hd : 1<d) (hp : p≤d)
    (he : p*e+1=d*k) : ((d-p)*e)%d=1 := by
  have eq : (d-p)*e+d*k=d*e+1 := by
    rw [←he,←Nat.add_assoc,←Nat.add_mul,Nat.sub_add_cancel hp]
  have hm := congrArg (fun x => x%d) eq
  rw [Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod] at hm
  have rr : (d*e+1)%d=1 := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
  rwa [rr] at hm

theorem reduce_exp (A B chart : Nat → Nat) (d p e k j : Nat)
    (hd : 1<d) (hp : p≤d) (hj : j<d) (he : p*e+1=d*k)
    (step : ∀ t<d, B (chart t)=chart ((t+1)%d))
    (undo : ∀ t<d, A (pow B p (chart t))=chart t) :
    pow A e (chart j)=B (chart j) := by
  rw [shift_iter _ _ d (d-p) e j hj (fun t ht => reverse_step A B chart d p t hp ht step undo)]
  rw [step j hj,←Nat.add_mod_mod,residue_flips d p e k hd hp he]

theorem reduce_period (A B chart : Nat → Nat) (d p k j : Nat) (hp:p≤d) (hj:j<d)
    (step : ∀ t<d, B (chart t)=chart ((t+1)%d))
    (undo : ∀ t<d, A (pow B p (chart t))=chart t) :
    pow A (d*k) (chart j)=chart j := by
  rw [shift_iter _ _ d (d-p) (d*k) j hj (fun t ht => reverse_step A B chart d p t hp ht step undo)]
  rw [←Nat.add_mod_mod,show (d-p)*(d*k)=d*((d-p)*k) by
      rw [←Nat.mul_assoc,Nat.mul_comm (d-p) d,Nat.mul_assoc],
    Nat.mul_mod_right,Nat.add_zero,Nat.mod_eq_of_lt hj]

private def AA (h : Nat) := CycleMap560.A (18*h+4)
private def BB (h : Nat) := CycleMap560.B (18*h+4)
private theorem us (h t : Nat) (hh : 1≤h) (ht : t<L h) :
    AA h (pow (BB h) 1 (smallDeck t))=smallDeck t := by
  have hx := small_ok h t ht
  have r := CycleMap560.recovers_action (18*h+4) (smallDeck t) (by omega) (by omega) hx.1
  rw [if_pos hx.2] at r
  exact r
private theorem ul (h t : Nat) (hh : 1≤h) (ht : t<M h) :
    AA h (pow (BB h) 2 (largeDeck h t))=largeDeck h t := by
  have hx := large_ok h t hh ht
  have r := CycleMap560.recovers_action (18*h+4) (largeDeck h t) (by omega) (by omega) hx.1
  simpa only [hx.2,if_false,pow,AA,BB] using r

private theorem zero_A (h k : Nat) : pow (AA h) k 0=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow,ih]; rfl

theorem half_power (h i : Nat) (hh : 1≤h) (hi : i≤18*h+4) :
    pow (CycleMap560.A (18*h+4)) (exp h) i=CycleMap560.B (18*h+4) i := by
  change pow (AA h) (exp h) i=BB h i
  by_cases hz : i=0
  · subst i
    exact zero_A h _
  by_cases sm : CycleMap560.small i
  · obtain ⟨j,hj,rfl⟩ := small_covers h i hi sm
    apply reduce_exp (AA h) (BB h) smallDeck (L h) 1 _ (7*h+5) j
    · unfold L; omega
    · unfold L; omega
    · exact hj
    · simpa using e_small h
    · exact fun t ht => small_next h t hh ht
    · exact fun t ht => us h t hh ht
  · obtain ⟨j,hj,rfl⟩ := large_covers h i hh (by omega) hi sm
    apply reduce_exp (AA h) (BB h) (largeDeck h) (M h) 2 _ (L h+2) j
    · unfold M; omega
    · unfold M; omega
    · exact hj
    · exact e_large h
    · exact fun t ht => large_next h t hh ht
    · exact fun t ht => ul h t hh ht

theorem full_period (h i : Nat) (hh : 1≤h) (hi : i≤18*h+4) :
    pow (CycleMap560.A (18*h+4)) (period h) i=i := by
  change pow (AA h) (period h) i=i
  by_cases hz : i=0
  · subst i; exact zero_A h _
  by_cases sm : CycleMap560.small i
  · obtain ⟨j,hj,rfl⟩ := small_covers h i hi sm
    apply reduce_period (AA h) (BB h) smallDeck (L h) 1 (M h) j (by unfold L;omega) hj
    · exact fun t ht => small_next h t hh ht
    · exact fun t ht => us h t hh ht
  · obtain ⟨j,hj,rfl⟩ := large_covers h i hh (by omega) hi sm
    rw [show period h=M h*L h by unfold period; exact Nat.mul_comm _ _]
    apply reduce_period (AA h) (BB h) (largeDeck h) (M h) 2 (L h) j (by unfold M;omega) hj
    · exact fun t ht => large_next h t hh ht
    · exact fun t ht => ul h t hh ht
#print axioms half_power
#print axioms full_period
end General562
