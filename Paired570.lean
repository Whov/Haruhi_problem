import Chart558
namespace Paired570
open Chart558

def m (h : Nat) := 14*h+3
def ls (h : Nat) := 6*h+1
def ll (h : Nat) := 8*h+3
def t (h j : Nat) : Nat :=
  if j=1 then 6*h+3 else if j=6*h+2 then 2
  else if j=6*h+3 then m h else if j=m h then 6*h+4 else (j+1)%m h
def s (j : Nat) := j+2
def l (h j : Nat) :=
  if j≤1 then j else if j=2 then 6*h+3 else if j=3 then m h else 6*h+j

theorem small_step (h j : Nat) (hh : 0<h) (hj : j<ls h) :
    t h (s j) = s ((j+1)%ls h) := by
  by_cases he : j+1=ls h
  · have a : s j=6*h+2 := by unfold s ls at *; omega
    rw [a,he,Nat.mod_self]
    simp [t,m,s,show 6*h+2≠1 by omega]
  · have a : j+1<ls h := by omega
    rw [Nat.mod_eq_of_lt a]
    unfold ls at a
    simp [t,s,m,show j+2≠1 by omega,show j≠6*h by omega,
      show j≠6*h+1 by omega,show j≠14*h+1 by omega,
      Nat.mod_eq_of_lt (by omega : j+2+1<14*h+3)]
    done

theorem large_step (h j : Nat) (hh : 0<h) (hj : j<ll h) :
    t h (l h j)=l h ((j+1)%ll h) := by
  have hll : 4<ll h := by unfold ll; omega
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ 4≤j by omega) with e|e|e|e|e
  · subst j
    simp [t,l,m,Nat.mod_eq_of_lt (show 1<ll h by omega),
      show 6*h+2≠0 by omega,show 6*h+3≠0 by omega,show 14*h+3≠0 by omega,
      Nat.mod_eq_of_lt (show 1<14*h+3 by omega)]
  · subst j
    simp [t,l,m,Nat.mod_eq_of_lt (show 2<ll h by omega)]
  · subst j
    simp [t,l,m,Nat.mod_eq_of_lt (show 3<ll h by omega),
      show 6*h+3≠1 by omega,show 6*h+3≠6*h+2 by omega]
  · subst j
    simp [t,l,m,Nat.mod_eq_of_lt hll,show 14*h+3≠1 by omega,
      show 14*h+3≠6*h+2 by omega,show 14*h+3≠6*h+3 by omega] <;> omega
  · by_cases endp : j+1=ll h
    · have jval : 6*h+j+1=m h := by unfold ll at endp; unfold m; omega
      rw [endp,Nat.mod_self]
      unfold l
      simp [show ¬j≤1 by omega,show j≠2 by omega,show j≠3 by omega,t,
        show 6*h+j≠1 by omega,show 6*h+j≠6*h+2 by omega,show 6*h+j≠6*h+3 by omega,
        show 6*h+j≠m h by omega,jval,Nat.mod_self]
    · have hnext : j+1<ll h := by omega
      rw [Nat.mod_eq_of_lt hnext]
      have hlt : 6*h+j+1<m h := by unfold m; unfold ll at hnext; omega
      simp [l,t,show ¬j≤1 by omega,show j≠2 by omega,show j≠3 by omega,
        show ¬j+1≤1 by omega,show j+1≠2 by omega,show j+1≠3 by omega,
        show 6*h+j≠1 by omega,show 6*h+j≠6*h+2 by omega,show 6*h+j≠6*h+3 by omega,
        show 6*h+j≠m h by omega,Nat.mod_eq_of_lt hlt]
      omega

theorem cover (h i : Nat) (hh : 0<h) (hi : i≤m h) :
    (∃ j<ls h, i=s j) ∨ (∃ j<ll h, i=l h j) := by
  have hll : 4<ll h := by unfold ll;omega
  by_cases a : i≤1
  · exact Or.inr ⟨i,by omega,by simp [l,a]⟩
  by_cases b : i≤6*h+2
  · exact Or.inl ⟨i-2,by unfold ls;omega,by unfold s;omega⟩
  by_cases c : i=6*h+3
  · exact Or.inr ⟨2,by omega,by simp [l,c]⟩
  by_cases d : i=m h
  · exact Or.inr ⟨3,by omega,by simp [l,d]⟩
  have he : 4≤i-6*h := by omega
  have hd : i-6*h<ll h := by unfold ll; unfold m at hi d; omega
  exact Or.inr ⟨i-6*h,hd,by simp [l,show ¬i-6*h≤1 by omega,show i-6*h≠2 by omega,
    show i-6*h≠3 by omega] <;> omega⟩

theorem iterate (f c : Nat→Nat) (d j k : Nat) (hj : j<d)
    (step : ∀ u<d, f (c u)=c ((u+1)%d)) :
    Chart558.pow f k (c j)=c ((j+k)%d) := by
  induction k with
  | zero => simp [Chart558.pow,Nat.mod_eq_of_lt hj]
  | succ k ih =>
    rw [Chart558.pow,ih,step _ (Nat.mod_lt _ (by omega)),Nat.mod_add_mod,Nat.add_assoc]

theorem cycle_return (h i q : Nat) (hh : 0<h) (hi : i≤m h)
    (hs : q%ls h=0) (hl : q%ll h=0) :
    pow (t h) q i=i := by
  rcases cover h i hh hi with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · rw [iterate _ _ (ls h) j q hj (fun u hu => small_step h u hh hu),
      Nat.add_mod,hs,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hj]
  · rw [iterate _ _ (ll h) j q hj (fun u hu => large_step h u hh hu),
      Nat.add_mod,hl,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hj]
theorem explicit_return (h i : Nat) (hh : 0<h) (hi : i≤m h) :
    pow (t h) (ls h*ll h) i=i :=
  cycle_return h i _ hh hi (Nat.mul_mod_right _ _) (Nat.mul_mod_left _ _)
#print axioms explicit_return

end Paired570
