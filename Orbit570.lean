import CycleMap560
import Chart558
namespace Orbit570
open Chart558

def GF (n i : Nat) : Nat :=
  if i=0 then 0 else if i=1 then 5 else if i=2 then 4 else if i+3≤n then i+3
  else if i+2=n then 2 else if i+1=n then 3 else 1
def RF (n i : Nat) : Nat := if i≤1 then i else if i<n then i+1 else 2

def D (i : Nat) : Nat := if i=5 then 6 else if i=6 then 5 else if i=7 then 8 else if i=8 then 7 else i
def Q (n i : Nat) := CycleMap560.B n (G n i)
def P (n i : Nat) := CycleMap560.B n (GF n (R n (G n (RF n (G n i)))))
def effect (i : Nat) : Nat :=
  if i=1 then 4 else if i=4 then 1 else if i≤8 then D i
  else if i%9=2 then i+2 else if i%9=4 then i-2
  else if i%9=7 then i+1 else if i%9=8 then i-1 else i

theorem D2 (i : Nat) : D (D i)=i := by
  by_cases h5 : i=5
  · subst i; decide
  by_cases h6 : i=6
  · subst i; decide
  by_cases h7 : i=7
  · subst i; decide
  by_cases h8 : i=8
  · subst i; decide
  simp [D,h5,h6,h7,h8]

theorem effect2 (i : Nat) : effect (effect i)=i := by
  by_cases hi : i≤8
  · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 by omega)
      with h|h|h|h|h|h|h|h|h <;> subst i <;> decide
  · by_cases h2 : i%9=2
    · have hj : (i+2)%9=4 := by omega
      have ha : ¬ i+2≤8 := by omega
      simp [effect,h2,hj,hi,ha,show i≠1 by omega,show i≠4 by omega,
        show i+2≠1 by omega,show i+2≠4 by omega]
    · by_cases h4 : i%9=4
      · have hj : (i-2)%9=2 := by omega
        have ha : ¬ i-2≤8 := by omega
        simp [effect,h2,h4,hj,hi,ha,show i≠1 by omega,show i≠4 by omega,
          show i-2≠1 by omega,show i-2≠4 by omega,Nat.sub_add_cancel (by omega : 2≤i)]
      · by_cases h7 : i%9=7
        · have hj : (i+1)%9=8 := by omega
          have ha : ¬ i+1≤8 := by omega
          simp [effect,h2,h4,h7,hj,hi,ha,show i≠1 by omega,show i≠4 by omega,
            show i+1≠1 by omega,show i+1≠4 by omega] <;> omega
        · by_cases h8 : i%9=8
          · have hj : (i-1)%9=7 := by omega
            have ha : ¬ i-1≤8 := by omega
            simp [effect,h2,h4,h7,h8,hj,hi,ha,show i≠1 by omega,show i≠4 by omega,
              show i-1≠1 by omega,show i-1≠4 by omega,Nat.sub_add_cancel (by omega : 1≤i)]
          · simp [effect,h2,h4,h7,h8,hi,show i≠1 by omega,show i≠4 by omega]

theorem D_comm (i : Nat) : effect (D i)=D (effect i) := by
  by_cases hi : i≤8
  · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 by omega)
      with h|h|h|h|h|h|h|h|h <;> subst i <;> decide
  · have hd (k : Nat) (hk : 8<k) : D k = k := by
      simp [D,show k≠5 by omega,show k≠6 by omega,show k≠7 by omega,show k≠8 by omega]
    rw [hd i (by omega),hd]
    unfold effect
    repeat' first | omega | split

theorem effect_bound (n i : Nat) (hn : 22≤n) (hnm : n%9=4) (hi : i≤n) : effect i≤n := by
  unfold effect D
  repeat' first | split | omega

theorem maxD (n i : Nat) (hn : 22≤n) (hi : i≤n) : D i≤n := by
  unfold D
  repeat' first | split | omega


theorem Q_effect (n i : Nat) (hn : 22≤n) (hnm : n%9=4) (hi : i≤n) :
    Q n i=effect i := by
  by_cases small : i≤8
  · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 by omega)
      with h|h|h|h|h|h|h|h|h <;> subst i <;>
      simp [Q,Chart558.G,CycleMap560.B,effect,D,
        show ¬ n-2≤0 by omega,show ¬ n-2≤1 by omega,show ¬ n-2≤2 by omega,
        show ¬ n-2≤3 by omega,show ¬ n-2≤4 by omega,show ¬ n-2≤5 by omega,
        show n-2≠0 by omega,show n-2≠1 by omega,show n-2≠2 by omega,show n-2≠3 by omega,
        show n-1≠0 by omega,show n-1≠1 by omega,show n-1≠2 by omega,show n-1≠3 by omega,
        show n≠0 by omega,show n≠1 by omega,show n≠2 by omega,show n≠3 by omega,
        show n-2≤n-1 by omega] <;> omega
  · have j : Chart558.G n i=i-3 := by
      simp [Chart558.G,show i≠0 by omega,show i≠1 by omega,show i≠2 by omega,
        show i≠3 by omega,show i≠4 by omega,show i≠5 by omega]
    unfold Q
    rw [j]
    simp only [CycleMap560.B,if_neg (show i-3≠0 by omega),if_neg (show i-3≠1 by omega),
      if_neg (show i-3≠2 by omega),if_neg (show i-3≠3 by omega),
      if_neg (show ¬ n-2≤i-3 by omega)]
    have rem : i%9=0 ∨ i%9=1 ∨ i%9=2 ∨ i%9=3 ∨ i%9=4 ∨
        i%9=5 ∨ i%9=6 ∨ i%9=7 ∨ i%9=8 := by omega
    rcases rem with r|r|r|r|r|r|r|r|r <;>
      have rr : (i-3)%9=(i%9+6)%9 := by omega
    all_goals rw [rr,r]; simp [effect,small,r,show i≠1 by omega,show i≠4 by omega] <;> omega

theorem correction (n i : Nat) (hn : 10≤n) (hi : i≤n) :
    GF n (R n (G n (RF n (G n i))))=G n (D i) := by
  by_cases small : i≤8
  · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 by omega)
      with h|h|h|h|h|h|h|h|h
    · subst i
      have h0 : G n 0 = 0 := by unfold G; repeat' first | omega | split
      have h1 : RF n 0 = 0 := by unfold RF; repeat' first | omega | split
      have h2 : G n 0 = 0 := by unfold G; repeat' first | omega | split
      have h3 : R n 0 = 0 := by unfold R; repeat' first | omega | split
      have h4 : GF n 0 = 0 := by unfold GF; repeat' first | omega | split
      have ht : D 0=0 := by decide
      have he : G n 0 = 0 := by unfold G; repeat' first | omega | split
      rw [h0,h1,h2,h3,h4,ht,he]
    · subst i
      have h0 : G n 1 = n := by unfold G; repeat' first | omega | split
      have h1 : RF n n = 2 := by unfold RF; repeat' first | omega | split
      have h2 : G n 2 = (n-2) := by unfold G; repeat' first | omega | split
      have h3 : R n (n-2) = (n-3) := by unfold R; repeat' first | omega | split
      have h4 : GF n (n-3) = n := by unfold GF; repeat' first | omega | split
      have ht : D 1=1 := by decide
      have he : G n 1 = n := by unfold G; repeat' first | omega | split
      rw [h0,h1,h2,h3,h4,ht,he]
    · subst i
      have h0 : G n 2 = (n-2) := by unfold G; repeat' first | omega | split
      have h1 : RF n (n-2) = (n-1) := by unfold RF; repeat' first | omega | split
      have h2 : G n (n-1) = (n-4) := by unfold G; repeat' first | omega | split
      have h3 : R n (n-4) = (n-5) := by unfold R; repeat' first | omega | split
      have h4 : GF n (n-5) = (n-2) := by unfold GF; repeat' first | omega | split
      have ht : D 2=2 := by decide
      have he : G n 2 = (n-2) := by unfold G; repeat' first | omega | split
      rw [h0,h1,h2,h3,h4,ht,he]
    · subst i
      have h0 : G n 3 = (n-1) := by unfold G; repeat' first | omega | split
      have h1 : RF n (n-1) = n := by unfold RF; repeat' first | omega | split
      have h2 : G n n = (n-3) := by unfold G; repeat' first | omega | split
      have h3 : R n (n-3) = (n-4) := by unfold R; repeat' first | omega | split
      have h4 : GF n (n-4) = (n-1) := by unfold GF; repeat' first | omega | split
      have ht : D 3=3 := by decide
      have he : G n 3 = (n-1) := by unfold G; repeat' first | omega | split
      rw [h0,h1,h2,h3,h4,ht,he]
    · subst i
      have h0 : G n 4 = 2 := by unfold G; repeat' first | omega | split
      have h1 : RF n 2 = 3 := by unfold RF; repeat' first | omega | split
      have h2 : G n 3 = (n-1) := by unfold G; repeat' first | omega | split
      have h3 : R n (n-1) = (n-2) := by unfold R; repeat' first | omega | split
      have h4 : GF n (n-2) = 2 := by unfold GF; repeat' first | omega | split
      have ht : D 4=4 := by decide
      have he : G n 4 = 2 := by unfold G; repeat' first | omega | split
      rw [h0,h1,h2,h3,h4,ht,he]
    · subst i
      have h0 : G n 5 = 1 := by unfold G; repeat' first | omega | split
      have h1 : RF n 1 = 1 := by unfold RF; repeat' first | omega | split
      have h2 : G n 1 = n := by unfold G; repeat' first | omega | split
      have h3 : R n n = (n-1) := by unfold R; repeat' first | omega | split
      have h4 : GF n (n-1) = 3 := by unfold GF; repeat' first | omega | split
      have ht : D 5=6 := by decide
      have he : G n 6 = 3 := by unfold G; repeat' first | omega | split
      rw [h0,h1,h2,h3,h4,ht,he]
    · subst i
      have h0 : G n 6 = 3 := by unfold G; repeat' first | omega | split
      have h1 : RF n 3 = 4 := by unfold RF; repeat' first | omega | split
      have h2 : G n 4 = 2 := by unfold G; repeat' first | omega | split
      have h3 : R n 2 = n := by unfold R; repeat' first | omega | split
      have h4 : GF n n = 1 := by unfold GF; repeat' first | omega | split
      have ht : D 6=5 := by decide
      have he : G n 5 = 1 := by unfold G; repeat' first | omega | split
      rw [h0,h1,h2,h3,h4,ht,he]
    · subst i
      have h0 : G n 7 = 4 := by unfold G; repeat' first | omega | split
      have h1 : RF n 4 = 5 := by unfold RF; repeat' first | omega | split
      have h2 : G n 5 = 1 := by unfold G; repeat' first | omega | split
      have h3 : R n 1 = 1 := by unfold R; repeat' first | omega | split
      have h4 : GF n 1 = 5 := by unfold GF; repeat' first | omega | split
      have ht : D 7=8 := by decide
      have he : G n 8 = 5 := by unfold G; repeat' first | omega | split
      rw [h0,h1,h2,h3,h4,ht,he]
    · subst i
      have h0 : G n 8 = 5 := by unfold G; repeat' first | omega | split
      have h1 : RF n 5 = 6 := by unfold RF; repeat' first | omega | split
      have h2 : G n 6 = 3 := by unfold G; repeat' first | omega | split
      have h3 : R n 3 = 2 := by unfold R; repeat' first | omega | split
      have h4 : GF n 2 = 4 := by unfold GF; repeat' first | omega | split
      have ht : D 8=7 := by decide
      have he : G n 7 = 4 := by unfold G; repeat' first | omega | split
      rw [h0,h1,h2,h3,h4,ht,he]
  · have gs (j : Nat) (hj : 6≤j) : G n j=j-3 := by
      simp [G,show j≠0 by omega,show j≠1 by omega,show j≠2 by omega,show j≠3 by omega,
        show j≠4 by omega,show j≠5 by omega]
    rw [gs i (by omega)]
    have rt : RF n (i-3)=i-2 := by simp [RF,show ¬i-3≤1 by omega,show i-3<n by omega]; omega
    rw [rt,gs (i-2) (by omega)]
    have r : R n (i-2-3)=i-6 := by simp [R,show ¬i-2-3≤1 by omega,show i-2-3≠2 by omega]; omega
    rw [r]
    have d : D i=i := by simp [D,show i≠5 by omega,show i≠6 by omega,show i≠7 by omega,show i≠8 by omega]
    rw [d,gs i (by omega)]
    simp [GF,show i-6≠0 by omega,show i-6≠1 by omega,show i-6≠2 by omega,show i-6+3≤n by omega]
    omega

theorem P_Q (n i : Nat) (hn : 22≤n) (hi : i≤n) : P n i=Q n (D i) := by
  unfold P Q
  rw [correction n i (by omega) hi]

end Orbit570
