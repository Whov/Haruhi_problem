import Chart558
namespace Chart558.Coord560

def GF (n i : Nat) : Nat :=
  if i=0 then 0 else if i=1 then 5 else if i=2 then 4 else if i+3≤n then i+3
  else if i+2=n then 2 else if i+1=n then 3 else 1
def RF (n i : Nat) : Nat := if i≤1 then i else if i<n then i+1 else 2

theorem rot2 (n i : Nat) (hn : 10 ≤ n) (hi : i ≤ n) :
    rot n 2 i = if i+2<n then i+2 else if i+2=n then 0 else if i+1=n then 1 else i := by
  unfold rot
  by_cases a : i+2<n
  · simp [a,Nat.mod_eq_of_lt a,show i<n by omega]
  by_cases b : i+2=n
  · simp [a,b,show i<n by omega]
  by_cases c : i+1=n
  · have e : i+2=n+1 := by omega
    have f : (n+1)%n=1 := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1<n)]
    simp [a,b,c,show i<n by omega,e,f] <;> omega
  · simp [a,b,c,show ¬i<n by omega]

theorem rotBack (n i : Nat) (hn : 10 ≤ n) (hi : i ≤ n) :
    rot (n-1) (n-4) i =
      if i<3 then i+(n-4) else if i<n-1 then i-3 else i := by
  unfold rot
  by_cases a : i<3
  · have b : i+(n-4)<n-1 := by omega
    simp [a,show i<n-1 by omega,Nat.mod_eq_of_lt b]
  by_cases b : i<n-1
  · have e : i+(n-4)=(n-1)+(i-3) := by omega
    have f : i-3<n-1 := by omega
    simp [a,b,e,Nat.add_mod_left,Nat.mod_eq_of_lt f]
  · simp [a,b]

set_option maxHeartbeats 3000000
theorem coordinate (n i : Nat) (hn : 13 ≤ n) (hi : i ≤ n) :
    GF n (GF n (GF n (U n (rot (n-1) (n-4) i)))) =
    GF n (R n (GF n (RF n (G n (Y n (rot n 2 i)))))) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∧ i+8≤n ∨ 4≤i ∧ i+8≤n ∨ i+7=n ∨ i+6=n ∨ i+5=n ∨ i+4=n ∨ i+3=n ∨ i+2=n ∨ i+1=n ∨ i=n by omega) with h|h|h|h|h|h|h|h|h|h|h|h|h
  · have a : rot (n-1) (n-4) i = (n + i - 4) := by
      rw [rotBack n i (by omega) hi]
      split <;> (first | omega | (split <;> omega))
    have b : rot n 2 i = (i + 2) := by
      rw [rot2 n i (by omega) hi]
      split <;> (first | omega | (split <;> (first | omega | (split <;> omega))))
    have a0 : U n (n + i - 4) = (n + i - 2) := by
      simp only [U,if_neg (show ¬ ((n + i - 4)=(0)) by omega),if_pos (show (n + i - 4)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have a1 : GF n (n + i - 2) = (2) := by
      simp only [GF,if_neg (show ¬ ((n + i - 2)=(0)) by omega),if_neg (show ¬ ((n + i - 2)=(1)) by omega),if_neg (show ¬ ((n + i - 2)=(2)) by omega),if_neg (show ¬ ((n + i - 2)+3≤n) by omega),if_pos (show (n + i - 2)+2=n by omega),ite_true,ite_false] <;> omega
    have a2 : GF n (2) = (4) := by
      simp only [GF,if_neg (show ¬ ((2)=(0)) by omega),if_neg (show ¬ ((2)=(1)) by omega),if_pos (show (2)=(2) by omega),ite_true,ite_false] <;> omega
    have a3 : GF n (4) = (7) := by
      simp only [GF,if_neg (show ¬ ((4)=(0)) by omega),if_neg (show ¬ ((4)=(1)) by omega),if_neg (show ¬ ((4)=(2)) by omega),if_pos (show (4)+3≤n by omega),ite_true,ite_false] <;> omega
    have b0 : Y n (i + 2) = (i + 5) := by
      simp only [Y,if_pos (show (i + 2)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have b1 : G n (i + 5) = (1) := by
      simp only [G,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_neg (show ¬ ((i + 5)=(3)) by omega),if_neg (show ¬ ((i + 5)=(4)) by omega),if_pos (show (i + 5)=(5) by omega),ite_true,ite_false] <;> omega
    have b2 : RF n (1) = (1) := by
      simp only [RF,if_pos (show (1)≤(1) by omega),ite_true,ite_false] <;> omega
    have b3 : GF n (1) = (5) := by
      simp only [GF,if_neg (show ¬ ((1)=(0)) by omega),if_pos (show (1)=(1) by omega),ite_true,ite_false] <;> omega
    have b4 : R n (5) = (4) := by
      simp only [R,if_neg (show ¬ ((5)≤(1)) by omega),if_neg (show ¬ ((5)=(2)) by omega),ite_true,ite_false] <;> omega
    have b5 : GF n (4) = (7) := by
      simp only [GF,if_neg (show ¬ ((4)=(0)) by omega),if_neg (show ¬ ((4)=(1)) by omega),if_neg (show ¬ ((4)=(2)) by omega),if_pos (show (4)+3≤n by omega),ite_true,ite_false] <;> omega
    rw [a,a0,a1,a2,a3,b,b0,b1,b2,b3,b4,b5] <;> omega
  · have a : rot (n-1) (n-4) i = (n + i - 4) := by
      rw [rotBack n i (by omega) hi]
      split <;> (first | omega | (split <;> omega))
    have b : rot n 2 i = (i + 2) := by
      rw [rot2 n i (by omega) hi]
      split <;> (first | omega | (split <;> (first | omega | (split <;> omega))))
    have a0 : U n (n + i - 4) = (n + i - 2) := by
      simp only [U,if_neg (show ¬ ((n + i - 4)=(0)) by omega),if_pos (show (n + i - 4)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have a1 : GF n (n + i - 2) = (3) := by
      simp only [GF,if_neg (show ¬ ((n + i - 2)=(0)) by omega),if_neg (show ¬ ((n + i - 2)=(1)) by omega),if_neg (show ¬ ((n + i - 2)=(2)) by omega),if_neg (show ¬ ((n + i - 2)+3≤n) by omega),if_neg (show ¬ ((n + i - 2)+2=n) by omega),if_pos (show (n + i - 2)+1=n by omega),ite_true,ite_false] <;> omega
    have a2 : GF n (3) = (6) := by
      simp only [GF,if_neg (show ¬ ((3)=(0)) by omega),if_neg (show ¬ ((3)=(1)) by omega),if_neg (show ¬ ((3)=(2)) by omega),if_pos (show (3)+3≤n by omega),ite_true,ite_false] <;> omega
    have a3 : GF n (6) = (9) := by
      simp only [GF,if_neg (show ¬ ((6)=(0)) by omega),if_neg (show ¬ ((6)=(1)) by omega),if_neg (show ¬ ((6)=(2)) by omega),if_pos (show (6)+3≤n by omega),ite_true,ite_false] <;> omega
    have b0 : Y n (i + 2) = (i + 5) := by
      simp only [Y,if_pos (show (i + 2)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have b1 : G n (i + 5) = (i + 2) := by
      simp only [G,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_neg (show ¬ ((i + 5)=(3)) by omega),if_neg (show ¬ ((i + 5)=(4)) by omega),if_neg (show ¬ ((i + 5)=(5)) by omega),ite_true,ite_false] <;> omega
    have b2 : RF n (i + 2) = (i + 3) := by
      simp only [RF,if_neg (show ¬ ((i + 2)≤(1)) by omega),if_pos (show (i + 2)<(n) by omega),ite_true,ite_false] <;> omega
    have b3 : GF n (i + 3) = (i + 6) := by
      simp only [GF,if_neg (show ¬ ((i + 3)=(0)) by omega),if_neg (show ¬ ((i + 3)=(1)) by omega),if_neg (show ¬ ((i + 3)=(2)) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
    have b4 : R n (i + 6) = (i + 5) := by
      simp only [R,if_neg (show ¬ ((i + 6)≤(1)) by omega),if_neg (show ¬ ((i + 6)=(2)) by omega),ite_true,ite_false] <;> omega
    have b5 : GF n (i + 5) = (i + 8) := by
      simp only [GF,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_pos (show (i + 5)+3≤n by omega),ite_true,ite_false] <;> omega
    rw [a,a0,a1,a2,a3,b,b0,b1,b2,b3,b4,b5] <;> omega
  · have a : rot (n-1) (n-4) i = (n + i - 4) := by
      rw [rotBack n i (by omega) hi]
      split <;> (first | omega | (split <;> omega))
    have b : rot n 2 i = (i + 2) := by
      rw [rot2 n i (by omega) hi]
      split <;> (first | omega | (split <;> (first | omega | (split <;> omega))))
    have a0 : U n (n + i - 4) = (2) := by
      simp only [U,if_neg (show ¬ ((n + i - 4)=(0)) by omega),if_neg (show ¬ ((n + i - 4)<(n - 2)) by omega),if_pos (show (n + i - 4)=(n - 2) by omega),ite_true,ite_false] <;> omega
    have a1 : GF n (2) = (4) := by
      simp only [GF,if_neg (show ¬ ((2)=(0)) by omega),if_neg (show ¬ ((2)=(1)) by omega),if_pos (show (2)=(2) by omega),ite_true,ite_false] <;> omega
    have a2 : GF n (4) = (7) := by
      simp only [GF,if_neg (show ¬ ((4)=(0)) by omega),if_neg (show ¬ ((4)=(1)) by omega),if_neg (show ¬ ((4)=(2)) by omega),if_pos (show (4)+3≤n by omega),ite_true,ite_false] <;> omega
    have a3 : GF n (7) = (10) := by
      simp only [GF,if_neg (show ¬ ((7)=(0)) by omega),if_neg (show ¬ ((7)=(1)) by omega),if_neg (show ¬ ((7)=(2)) by omega),if_pos (show (7)+3≤n by omega),ite_true,ite_false] <;> omega
    have b0 : Y n (i + 2) = (i + 5) := by
      simp only [Y,if_pos (show (i + 2)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have b1 : G n (i + 5) = (i + 2) := by
      simp only [G,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_neg (show ¬ ((i + 5)=(3)) by omega),if_neg (show ¬ ((i + 5)=(4)) by omega),if_neg (show ¬ ((i + 5)=(5)) by omega),ite_true,ite_false] <;> omega
    have b2 : RF n (i + 2) = (i + 3) := by
      simp only [RF,if_neg (show ¬ ((i + 2)≤(1)) by omega),if_pos (show (i + 2)<(n) by omega),ite_true,ite_false] <;> omega
    have b3 : GF n (i + 3) = (i + 6) := by
      simp only [GF,if_neg (show ¬ ((i + 3)=(0)) by omega),if_neg (show ¬ ((i + 3)=(1)) by omega),if_neg (show ¬ ((i + 3)=(2)) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
    have b4 : R n (i + 6) = (i + 5) := by
      simp only [R,if_neg (show ¬ ((i + 6)≤(1)) by omega),if_neg (show ¬ ((i + 6)=(2)) by omega),ite_true,ite_false] <;> omega
    have b5 : GF n (i + 5) = (i + 8) := by
      simp only [GF,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_pos (show (i + 5)+3≤n by omega),ite_true,ite_false] <;> omega
    rw [a,a0,a1,a2,a3,b,b0,b1,b2,b3,b4,b5] <;> omega
  · have a : rot (n-1) (n-4) i = (i - 3) := by
      rw [rotBack n i (by omega) hi]
      split <;> (first | omega | (split <;> omega))
    have b : rot n 2 i = (i + 2) := by
      rw [rot2 n i (by omega) hi]
      split <;> (first | omega | (split <;> (first | omega | (split <;> omega))))
    have a0 : U n (i - 3) = (1) := by
      simp only [U,if_pos (show (i - 3)=(0) by omega),ite_true,ite_false] <;> omega
    have a1 : GF n (1) = (5) := by
      simp only [GF,if_neg (show ¬ ((1)=(0)) by omega),if_pos (show (1)=(1) by omega),ite_true,ite_false] <;> omega
    have a2 : GF n (5) = (8) := by
      simp only [GF,if_neg (show ¬ ((5)=(0)) by omega),if_neg (show ¬ ((5)=(1)) by omega),if_neg (show ¬ ((5)=(2)) by omega),if_pos (show (5)+3≤n by omega),ite_true,ite_false] <;> omega
    have a3 : GF n (8) = (11) := by
      simp only [GF,if_neg (show ¬ ((8)=(0)) by omega),if_neg (show ¬ ((8)=(1)) by omega),if_neg (show ¬ ((8)=(2)) by omega),if_pos (show (8)+3≤n by omega),ite_true,ite_false] <;> omega
    have b0 : Y n (i + 2) = (i + 5) := by
      simp only [Y,if_pos (show (i + 2)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have b1 : G n (i + 5) = (i + 2) := by
      simp only [G,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_neg (show ¬ ((i + 5)=(3)) by omega),if_neg (show ¬ ((i + 5)=(4)) by omega),if_neg (show ¬ ((i + 5)=(5)) by omega),ite_true,ite_false] <;> omega
    have b2 : RF n (i + 2) = (i + 3) := by
      simp only [RF,if_neg (show ¬ ((i + 2)≤(1)) by omega),if_pos (show (i + 2)<(n) by omega),ite_true,ite_false] <;> omega
    have b3 : GF n (i + 3) = (i + 6) := by
      simp only [GF,if_neg (show ¬ ((i + 3)=(0)) by omega),if_neg (show ¬ ((i + 3)=(1)) by omega),if_neg (show ¬ ((i + 3)=(2)) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
    have b4 : R n (i + 6) = (i + 5) := by
      simp only [R,if_neg (show ¬ ((i + 6)≤(1)) by omega),if_neg (show ¬ ((i + 6)=(2)) by omega),ite_true,ite_false] <;> omega
    have b5 : GF n (i + 5) = (i + 8) := by
      simp only [GF,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_pos (show (i + 5)+3≤n by omega),ite_true,ite_false] <;> omega
    rw [a,a0,a1,a2,a3,b,b0,b1,b2,b3,b4,b5] <;> omega
  · have a : rot (n-1) (n-4) i = (i - 3) := by
      rw [rotBack n i (by omega) hi]
      split <;> (first | omega | (split <;> omega))
    have b : rot n 2 i = (i + 2) := by
      rw [rot2 n i (by omega) hi]
      split <;> (first | omega | (split <;> (first | omega | (split <;> omega))))
    have a0 : U n (i - 3) = (i - 1) := by
      simp only [U,if_neg (show ¬ ((i - 3)=(0)) by omega),if_pos (show (i - 3)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have a1 : GF n (i - 1) = (i + 2) := by
      simp only [GF,if_neg (show ¬ ((i - 1)=(0)) by omega),if_neg (show ¬ ((i - 1)=(1)) by omega),if_neg (show ¬ ((i - 1)=(2)) by omega),if_pos (show (i - 1)+3≤n by omega),ite_true,ite_false] <;> omega
    have a2 : GF n (i + 2) = (i + 5) := by
      simp only [GF,if_neg (show ¬ ((i + 2)=(0)) by omega),if_neg (show ¬ ((i + 2)=(1)) by omega),if_neg (show ¬ ((i + 2)=(2)) by omega),if_pos (show (i + 2)+3≤n by omega),ite_true,ite_false] <;> omega
    have a3 : GF n (i + 5) = (i + 8) := by
      simp only [GF,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_pos (show (i + 5)+3≤n by omega),ite_true,ite_false] <;> omega
    have b0 : Y n (i + 2) = (i + 5) := by
      simp only [Y,if_pos (show (i + 2)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have b1 : G n (i + 5) = (i + 2) := by
      simp only [G,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_neg (show ¬ ((i + 5)=(3)) by omega),if_neg (show ¬ ((i + 5)=(4)) by omega),if_neg (show ¬ ((i + 5)=(5)) by omega),ite_true,ite_false] <;> omega
    have b2 : RF n (i + 2) = (i + 3) := by
      simp only [RF,if_neg (show ¬ ((i + 2)≤(1)) by omega),if_pos (show (i + 2)<(n) by omega),ite_true,ite_false] <;> omega
    have b3 : GF n (i + 3) = (i + 6) := by
      simp only [GF,if_neg (show ¬ ((i + 3)=(0)) by omega),if_neg (show ¬ ((i + 3)=(1)) by omega),if_neg (show ¬ ((i + 3)=(2)) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
    have b4 : R n (i + 6) = (i + 5) := by
      simp only [R,if_neg (show ¬ ((i + 6)≤(1)) by omega),if_neg (show ¬ ((i + 6)=(2)) by omega),ite_true,ite_false] <;> omega
    have b5 : GF n (i + 5) = (i + 8) := by
      simp only [GF,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_pos (show (i + 5)+3≤n by omega),ite_true,ite_false] <;> omega
    rw [a,a0,a1,a2,a3,b,b0,b1,b2,b3,b4,b5] <;> omega
  · have a : rot (n-1) (n-4) i = (i - 3) := by
      rw [rotBack n i (by omega) hi]
      split <;> (first | omega | (split <;> omega))
    have b : rot n 2 i = (i + 2) := by
      rw [rot2 n i (by omega) hi]
      split <;> (first | omega | (split <;> (first | omega | (split <;> omega))))
    have a0 : U n (i - 3) = (i - 1) := by
      simp only [U,if_neg (show ¬ ((i - 3)=(0)) by omega),if_pos (show (i - 3)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have a1 : GF n (i - 1) = (i + 2) := by
      simp only [GF,if_neg (show ¬ ((i - 1)=(0)) by omega),if_neg (show ¬ ((i - 1)=(1)) by omega),if_neg (show ¬ ((i - 1)=(2)) by omega),if_pos (show (i - 1)+3≤n by omega),ite_true,ite_false] <;> omega
    have a2 : GF n (i + 2) = (i + 5) := by
      simp only [GF,if_neg (show ¬ ((i + 2)=(0)) by omega),if_neg (show ¬ ((i + 2)=(1)) by omega),if_neg (show ¬ ((i + 2)=(2)) by omega),if_pos (show (i + 2)+3≤n by omega),ite_true,ite_false] <;> omega
    have a3 : GF n (i + 5) = (2) := by
      simp only [GF,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_neg (show ¬ ((i + 5)+3≤n) by omega),if_pos (show (i + 5)+2=n by omega),ite_true,ite_false] <;> omega
    have b0 : Y n (i + 2) = (i + 5) := by
      simp only [Y,if_pos (show (i + 2)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have b1 : G n (i + 5) = (i + 2) := by
      simp only [G,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_neg (show ¬ ((i + 5)=(3)) by omega),if_neg (show ¬ ((i + 5)=(4)) by omega),if_neg (show ¬ ((i + 5)=(5)) by omega),ite_true,ite_false] <;> omega
    have b2 : RF n (i + 2) = (i + 3) := by
      simp only [RF,if_neg (show ¬ ((i + 2)≤(1)) by omega),if_pos (show (i + 2)<(n) by omega),ite_true,ite_false] <;> omega
    have b3 : GF n (i + 3) = (i + 6) := by
      simp only [GF,if_neg (show ¬ ((i + 3)=(0)) by omega),if_neg (show ¬ ((i + 3)=(1)) by omega),if_neg (show ¬ ((i + 3)=(2)) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
    have b4 : R n (i + 6) = (i + 5) := by
      simp only [R,if_neg (show ¬ ((i + 6)≤(1)) by omega),if_neg (show ¬ ((i + 6)=(2)) by omega),ite_true,ite_false] <;> omega
    have b5 : GF n (i + 5) = (2) := by
      simp only [GF,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_neg (show ¬ ((i + 5)+3≤n) by omega),if_pos (show (i + 5)+2=n by omega),ite_true,ite_false] <;> omega
    rw [a,a0,a1,a2,a3,b,b0,b1,b2,b3,b4,b5] <;> omega
  · have a : rot (n-1) (n-4) i = (i - 3) := by
      rw [rotBack n i (by omega) hi]
      split <;> (first | omega | (split <;> omega))
    have b : rot n 2 i = (i + 2) := by
      rw [rot2 n i (by omega) hi]
      split <;> (first | omega | (split <;> (first | omega | (split <;> omega))))
    have a0 : U n (i - 3) = (i - 1) := by
      simp only [U,if_neg (show ¬ ((i - 3)=(0)) by omega),if_pos (show (i - 3)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have a1 : GF n (i - 1) = (i + 2) := by
      simp only [GF,if_neg (show ¬ ((i - 1)=(0)) by omega),if_neg (show ¬ ((i - 1)=(1)) by omega),if_neg (show ¬ ((i - 1)=(2)) by omega),if_pos (show (i - 1)+3≤n by omega),ite_true,ite_false] <;> omega
    have a2 : GF n (i + 2) = (i + 5) := by
      simp only [GF,if_neg (show ¬ ((i + 2)=(0)) by omega),if_neg (show ¬ ((i + 2)=(1)) by omega),if_neg (show ¬ ((i + 2)=(2)) by omega),if_pos (show (i + 2)+3≤n by omega),ite_true,ite_false] <;> omega
    have a3 : GF n (i + 5) = (3) := by
      simp only [GF,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_neg (show ¬ ((i + 5)+3≤n) by omega),if_neg (show ¬ ((i + 5)+2=n) by omega),if_pos (show (i + 5)+1=n by omega),ite_true,ite_false] <;> omega
    have b0 : Y n (i + 2) = (i + 5) := by
      simp only [Y,if_pos (show (i + 2)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have b1 : G n (i + 5) = (i + 2) := by
      simp only [G,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_neg (show ¬ ((i + 5)=(3)) by omega),if_neg (show ¬ ((i + 5)=(4)) by omega),if_neg (show ¬ ((i + 5)=(5)) by omega),ite_true,ite_false] <;> omega
    have b2 : RF n (i + 2) = (i + 3) := by
      simp only [RF,if_neg (show ¬ ((i + 2)≤(1)) by omega),if_pos (show (i + 2)<(n) by omega),ite_true,ite_false] <;> omega
    have b3 : GF n (i + 3) = (i + 6) := by
      simp only [GF,if_neg (show ¬ ((i + 3)=(0)) by omega),if_neg (show ¬ ((i + 3)=(1)) by omega),if_neg (show ¬ ((i + 3)=(2)) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
    have b4 : R n (i + 6) = (i + 5) := by
      simp only [R,if_neg (show ¬ ((i + 6)≤(1)) by omega),if_neg (show ¬ ((i + 6)=(2)) by omega),ite_true,ite_false] <;> omega
    have b5 : GF n (i + 5) = (3) := by
      simp only [GF,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_neg (show ¬ ((i + 5)+3≤n) by omega),if_neg (show ¬ ((i + 5)+2=n) by omega),if_pos (show (i + 5)+1=n by omega),ite_true,ite_false] <;> omega
    rw [a,a0,a1,a2,a3,b,b0,b1,b2,b3,b4,b5] <;> omega
  · have a : rot (n-1) (n-4) i = (i - 3) := by
      rw [rotBack n i (by omega) hi]
      split <;> (first | omega | (split <;> omega))
    have b : rot n 2 i = (i + 2) := by
      rw [rot2 n i (by omega) hi]
      split <;> (first | omega | (split <;> (first | omega | (split <;> omega))))
    have a0 : U n (i - 3) = (i - 1) := by
      simp only [U,if_neg (show ¬ ((i - 3)=(0)) by omega),if_pos (show (i - 3)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have a1 : GF n (i - 1) = (i + 2) := by
      simp only [GF,if_neg (show ¬ ((i - 1)=(0)) by omega),if_neg (show ¬ ((i - 1)=(1)) by omega),if_neg (show ¬ ((i - 1)=(2)) by omega),if_pos (show (i - 1)+3≤n by omega),ite_true,ite_false] <;> omega
    have a2 : GF n (i + 2) = (i + 5) := by
      simp only [GF,if_neg (show ¬ ((i + 2)=(0)) by omega),if_neg (show ¬ ((i + 2)=(1)) by omega),if_neg (show ¬ ((i + 2)=(2)) by omega),if_pos (show (i + 2)+3≤n by omega),ite_true,ite_false] <;> omega
    have a3 : GF n (i + 5) = (1) := by
      simp only [GF,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_neg (show ¬ ((i + 5)+3≤n) by omega),if_neg (show ¬ ((i + 5)+2=n) by omega),if_neg (show ¬ ((i + 5)+1=n) by omega),ite_true,ite_false] <;> omega
    have b0 : Y n (i + 2) = (i + 5) := by
      simp only [Y,if_pos (show (i + 2)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have b1 : G n (i + 5) = (i + 2) := by
      simp only [G,if_neg (show ¬ ((i + 5)=(0)) by omega),if_neg (show ¬ ((i + 5)=(1)) by omega),if_neg (show ¬ ((i + 5)=(2)) by omega),if_neg (show ¬ ((i + 5)=(3)) by omega),if_neg (show ¬ ((i + 5)=(4)) by omega),if_neg (show ¬ ((i + 5)=(5)) by omega),ite_true,ite_false] <;> omega
    have b2 : RF n (i + 2) = (i + 3) := by
      simp only [RF,if_neg (show ¬ ((i + 2)≤(1)) by omega),if_pos (show (i + 2)<(n) by omega),ite_true,ite_false] <;> omega
    have b3 : GF n (i + 3) = (2) := by
      simp only [GF,if_neg (show ¬ ((i + 3)=(0)) by omega),if_neg (show ¬ ((i + 3)=(1)) by omega),if_neg (show ¬ ((i + 3)=(2)) by omega),if_neg (show ¬ ((i + 3)+3≤n) by omega),if_pos (show (i + 3)+2=n by omega),ite_true,ite_false] <;> omega
    have b4 : R n (2) = (n) := by
      simp only [R,if_neg (show ¬ ((2)≤(1)) by omega),if_pos (show (2)=(2) by omega),ite_true,ite_false] <;> omega
    have b5 : GF n (n) = (1) := by
      simp only [GF,if_neg (show ¬ ((n)=(0)) by omega),if_neg (show ¬ ((n)=(1)) by omega),if_neg (show ¬ ((n)=(2)) by omega),if_neg (show ¬ ((n)+3≤n) by omega),if_neg (show ¬ ((n)+2=n) by omega),if_neg (show ¬ ((n)+1=n) by omega),ite_true,ite_false] <;> omega
    rw [a,a0,a1,a2,a3,b,b0,b1,b2,b3,b4,b5] <;> omega
  · have a : rot (n-1) (n-4) i = (i - 3) := by
      rw [rotBack n i (by omega) hi]
      split <;> (first | omega | (split <;> omega))
    have b : rot n 2 i = (i + 2) := by
      rw [rot2 n i (by omega) hi]
      split <;> (first | omega | (split <;> (first | omega | (split <;> omega))))
    have a0 : U n (i - 3) = (i - 1) := by
      simp only [U,if_neg (show ¬ ((i - 3)=(0)) by omega),if_pos (show (i - 3)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have a1 : GF n (i - 1) = (i + 2) := by
      simp only [GF,if_neg (show ¬ ((i - 1)=(0)) by omega),if_neg (show ¬ ((i - 1)=(1)) by omega),if_neg (show ¬ ((i - 1)=(2)) by omega),if_pos (show (i - 1)+3≤n by omega),ite_true,ite_false] <;> omega
    have a2 : GF n (i + 2) = (2) := by
      simp only [GF,if_neg (show ¬ ((i + 2)=(0)) by omega),if_neg (show ¬ ((i + 2)=(1)) by omega),if_neg (show ¬ ((i + 2)=(2)) by omega),if_neg (show ¬ ((i + 2)+3≤n) by omega),if_pos (show (i + 2)+2=n by omega),ite_true,ite_false] <;> omega
    have a3 : GF n (2) = (4) := by
      simp only [GF,if_neg (show ¬ ((2)=(0)) by omega),if_neg (show ¬ ((2)=(1)) by omega),if_pos (show (2)=(2) by omega),ite_true,ite_false] <;> omega
    have b0 : Y n (i + 2) = (2) := by
      simp only [Y,if_neg (show ¬ ((i + 2)<(n - 2)) by omega),if_pos (show (i + 2)=(n - 2) by omega),ite_true,ite_false] <;> omega
    have b1 : G n (2) = (n - 2) := by
      simp only [G,if_neg (show ¬ ((2)=(0)) by omega),if_neg (show ¬ ((2)=(1)) by omega),if_pos (show (2)=(2) by omega),ite_true,ite_false] <;> omega
    have b2 : RF n (n - 2) = (n - 1) := by
      simp only [RF,if_neg (show ¬ ((n - 2)≤(1)) by omega),if_pos (show (n - 2)<(n) by omega),ite_true,ite_false] <;> omega
    have b3 : GF n (n - 1) = (3) := by
      simp only [GF,if_neg (show ¬ ((n - 1)=(0)) by omega),if_neg (show ¬ ((n - 1)=(1)) by omega),if_neg (show ¬ ((n - 1)=(2)) by omega),if_neg (show ¬ ((n - 1)+3≤n) by omega),if_neg (show ¬ ((n - 1)+2=n) by omega),if_pos (show (n - 1)+1=n by omega),ite_true,ite_false] <;> omega
    have b4 : R n (3) = (2) := by
      simp only [R,if_neg (show ¬ ((3)≤(1)) by omega),if_neg (show ¬ ((3)=(2)) by omega),ite_true,ite_false] <;> omega
    have b5 : GF n (2) = (4) := by
      simp only [GF,if_neg (show ¬ ((2)=(0)) by omega),if_neg (show ¬ ((2)=(1)) by omega),if_pos (show (2)=(2) by omega),ite_true,ite_false] <;> omega
    rw [a,a0,a1,a2,a3,b,b0,b1,b2,b3,b4,b5] <;> omega
  · have a : rot (n-1) (n-4) i = (i - 3) := by
      rw [rotBack n i (by omega) hi]
      split <;> (first | omega | (split <;> omega))
    have b : rot n 2 i = (i + 2) := by
      rw [rot2 n i (by omega) hi]
      split <;> (first | omega | (split <;> (first | omega | (split <;> omega))))
    have a0 : U n (i - 3) = (i - 1) := by
      simp only [U,if_neg (show ¬ ((i - 3)=(0)) by omega),if_pos (show (i - 3)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have a1 : GF n (i - 1) = (i + 2) := by
      simp only [GF,if_neg (show ¬ ((i - 1)=(0)) by omega),if_neg (show ¬ ((i - 1)=(1)) by omega),if_neg (show ¬ ((i - 1)=(2)) by omega),if_pos (show (i - 1)+3≤n by omega),ite_true,ite_false] <;> omega
    have a2 : GF n (i + 2) = (3) := by
      simp only [GF,if_neg (show ¬ ((i + 2)=(0)) by omega),if_neg (show ¬ ((i + 2)=(1)) by omega),if_neg (show ¬ ((i + 2)=(2)) by omega),if_neg (show ¬ ((i + 2)+3≤n) by omega),if_neg (show ¬ ((i + 2)+2=n) by omega),if_pos (show (i + 2)+1=n by omega),ite_true,ite_false] <;> omega
    have a3 : GF n (3) = (6) := by
      simp only [GF,if_neg (show ¬ ((3)=(0)) by omega),if_neg (show ¬ ((3)=(1)) by omega),if_neg (show ¬ ((3)=(2)) by omega),if_pos (show (3)+3≤n by omega),ite_true,ite_false] <;> omega
    have b0 : Y n (i + 2) = (1) := by
      simp only [Y,if_neg (show ¬ ((i + 2)<(n - 2)) by omega),if_neg (show ¬ ((i + 2)=(n - 2)) by omega),if_pos (show (i + 2)=(n - 1) by omega),ite_true,ite_false] <;> omega
    have b1 : G n (1) = (n) := by
      simp only [G,if_neg (show ¬ ((1)=(0)) by omega),if_pos (show (1)=(1) by omega),ite_true,ite_false] <;> omega
    have b2 : RF n (n) = (2) := by
      simp only [RF,if_neg (show ¬ ((n)≤(1)) by omega),if_neg (show ¬ ((n)<(n)) by omega),ite_true,ite_false] <;> omega
    have b3 : GF n (2) = (4) := by
      simp only [GF,if_neg (show ¬ ((2)=(0)) by omega),if_neg (show ¬ ((2)=(1)) by omega),if_pos (show (2)=(2) by omega),ite_true,ite_false] <;> omega
    have b4 : R n (4) = (3) := by
      simp only [R,if_neg (show ¬ ((4)≤(1)) by omega),if_neg (show ¬ ((4)=(2)) by omega),ite_true,ite_false] <;> omega
    have b5 : GF n (3) = (6) := by
      simp only [GF,if_neg (show ¬ ((3)=(0)) by omega),if_neg (show ¬ ((3)=(1)) by omega),if_neg (show ¬ ((3)=(2)) by omega),if_pos (show (3)+3≤n by omega),ite_true,ite_false] <;> omega
    rw [a,a0,a1,a2,a3,b,b0,b1,b2,b3,b4,b5] <;> omega
  · have a : rot (n-1) (n-4) i = (i - 3) := by
      rw [rotBack n i (by omega) hi]
      split <;> (first | omega | (split <;> omega))
    have b : rot n 2 i = (0) := by
      rw [rot2 n i (by omega) hi]
      split <;> (first | omega | (split <;> (first | omega | (split <;> omega))))
    have a0 : U n (i - 3) = (i - 1) := by
      simp only [U,if_neg (show ¬ ((i - 3)=(0)) by omega),if_pos (show (i - 3)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have a1 : GF n (i - 1) = (i + 2) := by
      simp only [GF,if_neg (show ¬ ((i - 1)=(0)) by omega),if_neg (show ¬ ((i - 1)=(1)) by omega),if_neg (show ¬ ((i - 1)=(2)) by omega),if_pos (show (i - 1)+3≤n by omega),ite_true,ite_false] <;> omega
    have a2 : GF n (i + 2) = (1) := by
      simp only [GF,if_neg (show ¬ ((i + 2)=(0)) by omega),if_neg (show ¬ ((i + 2)=(1)) by omega),if_neg (show ¬ ((i + 2)=(2)) by omega),if_neg (show ¬ ((i + 2)+3≤n) by omega),if_neg (show ¬ ((i + 2)+2=n) by omega),if_neg (show ¬ ((i + 2)+1=n) by omega),ite_true,ite_false] <;> omega
    have a3 : GF n (1) = (5) := by
      simp only [GF,if_neg (show ¬ ((1)=(0)) by omega),if_pos (show (1)=(1) by omega),ite_true,ite_false] <;> omega
    have b0 : Y n (0) = (3) := by
      simp only [Y,if_pos (show (0)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have b1 : G n (3) = (n - 1) := by
      simp only [G,if_neg (show ¬ ((3)=(0)) by omega),if_neg (show ¬ ((3)=(1)) by omega),if_neg (show ¬ ((3)=(2)) by omega),if_pos (show (3)=(3) by omega),ite_true,ite_false] <;> omega
    have b2 : RF n (n - 1) = (n) := by
      simp only [RF,if_neg (show ¬ ((n - 1)≤(1)) by omega),if_pos (show (n - 1)<(n) by omega),ite_true,ite_false] <;> omega
    have b3 : GF n (n) = (1) := by
      simp only [GF,if_neg (show ¬ ((n)=(0)) by omega),if_neg (show ¬ ((n)=(1)) by omega),if_neg (show ¬ ((n)=(2)) by omega),if_neg (show ¬ ((n)+3≤n) by omega),if_neg (show ¬ ((n)+2=n) by omega),if_neg (show ¬ ((n)+1=n) by omega),ite_true,ite_false] <;> omega
    have b4 : R n (1) = (1) := by
      simp only [R,if_pos (show (1)≤(1) by omega),ite_true,ite_false] <;> omega
    have b5 : GF n (1) = (5) := by
      simp only [GF,if_neg (show ¬ ((1)=(0)) by omega),if_pos (show (1)=(1) by omega),ite_true,ite_false] <;> omega
    rw [a,a0,a1,a2,a3,b,b0,b1,b2,b3,b4,b5] <;> omega
  · have a : rot (n-1) (n-4) i = (i) := by
      rw [rotBack n i (by omega) hi]
      split <;> (first | omega | (split <;> omega))
    have b : rot n 2 i = (1) := by
      rw [rot2 n i (by omega) hi]
      split <;> (first | omega | (split <;> (first | omega | (split <;> omega))))
    have a0 : U n (i) = (n) := by
      simp only [U,if_neg (show ¬ ((i)=(0)) by omega),if_neg (show ¬ ((i)<(n - 2)) by omega),if_neg (show ¬ ((i)=(n - 2)) by omega),if_pos (show (i)=(n - 1) by omega),ite_true,ite_false] <;> omega
    have a1 : GF n (n) = (1) := by
      simp only [GF,if_neg (show ¬ ((n)=(0)) by omega),if_neg (show ¬ ((n)=(1)) by omega),if_neg (show ¬ ((n)=(2)) by omega),if_neg (show ¬ ((n)+3≤n) by omega),if_neg (show ¬ ((n)+2=n) by omega),if_neg (show ¬ ((n)+1=n) by omega),ite_true,ite_false] <;> omega
    have a2 : GF n (1) = (5) := by
      simp only [GF,if_neg (show ¬ ((1)=(0)) by omega),if_pos (show (1)=(1) by omega),ite_true,ite_false] <;> omega
    have a3 : GF n (5) = (8) := by
      simp only [GF,if_neg (show ¬ ((5)=(0)) by omega),if_neg (show ¬ ((5)=(1)) by omega),if_neg (show ¬ ((5)=(2)) by omega),if_pos (show (5)+3≤n by omega),ite_true,ite_false] <;> omega
    have b0 : Y n (1) = (4) := by
      simp only [Y,if_pos (show (1)<(n - 2) by omega),ite_true,ite_false] <;> omega
    have b1 : G n (4) = (2) := by
      simp only [G,if_neg (show ¬ ((4)=(0)) by omega),if_neg (show ¬ ((4)=(1)) by omega),if_neg (show ¬ ((4)=(2)) by omega),if_neg (show ¬ ((4)=(3)) by omega),if_pos (show (4)=(4) by omega),ite_true,ite_false] <;> omega
    have b2 : RF n (2) = (3) := by
      simp only [RF,if_neg (show ¬ ((2)≤(1)) by omega),if_pos (show (2)<(n) by omega),ite_true,ite_false] <;> omega
    have b3 : GF n (3) = (6) := by
      simp only [GF,if_neg (show ¬ ((3)=(0)) by omega),if_neg (show ¬ ((3)=(1)) by omega),if_neg (show ¬ ((3)=(2)) by omega),if_pos (show (3)+3≤n by omega),ite_true,ite_false] <;> omega
    have b4 : R n (6) = (5) := by
      simp only [R,if_neg (show ¬ ((6)≤(1)) by omega),if_neg (show ¬ ((6)=(2)) by omega),ite_true,ite_false] <;> omega
    have b5 : GF n (5) = (8) := by
      simp only [GF,if_neg (show ¬ ((5)=(0)) by omega),if_neg (show ¬ ((5)=(1)) by omega),if_neg (show ¬ ((5)=(2)) by omega),if_pos (show (5)+3≤n by omega),ite_true,ite_false] <;> omega
    rw [a,a0,a1,a2,a3,b,b0,b1,b2,b3,b4,b5] <;> omega
  · have a : rot (n-1) (n-4) i = (i) := by
      rw [rotBack n i (by omega) hi]
      split <;> (first | omega | (split <;> omega))
    have b : rot n 2 i = (n) := by
      rw [rot2 n i (by omega) hi]
      split <;> (first | omega | (split <;> (first | omega | (split <;> omega))))
    have a0 : U n (i) = (0) := by
      simp only [U,if_neg (show ¬ ((i)=(0)) by omega),if_neg (show ¬ ((i)<(n - 2)) by omega),if_neg (show ¬ ((i)=(n - 2)) by omega),if_neg (show ¬ ((i)=(n - 1)) by omega),ite_true,ite_false] <;> omega
    have a1 : GF n (0) = (0) := by
      simp only [GF,if_pos (show (0)=(0) by omega),ite_true,ite_false] <;> omega
    have a2 : GF n (0) = (0) := by
      simp only [GF,if_pos (show (0)=(0) by omega),ite_true,ite_false] <;> omega
    have a3 : GF n (0) = (0) := by
      simp only [GF,if_pos (show (0)=(0) by omega),ite_true,ite_false] <;> omega
    have b0 : Y n (n) = (0) := by
      simp only [Y,if_neg (show ¬ ((n)<(n - 2)) by omega),if_neg (show ¬ ((n)=(n - 2)) by omega),if_neg (show ¬ ((n)=(n - 1)) by omega),ite_true,ite_false] <;> omega
    have b1 : G n (0) = (0) := by
      simp only [G,if_pos (show (0)=(0) by omega),ite_true,ite_false] <;> omega
    have b2 : RF n (0) = (0) := by
      simp only [RF,if_pos (show (0)≤(1) by omega),ite_true,ite_false] <;> omega
    have b3 : GF n (0) = (0) := by
      simp only [GF,if_pos (show (0)=(0) by omega),ite_true,ite_false] <;> omega
    have b4 : R n (0) = (0) := by
      simp only [R,if_pos (show (0)≤(1) by omega),ite_true,ite_false] <;> omega
    have b5 : GF n (0) = (0) := by
      simp only [GF,if_pos (show (0)=(0) by omega),ite_true,ite_false] <;> omega
    rw [a,a0,a1,a2,a3,b,b0,b1,b2,b3,b4,b5] <;> omega

#print axioms coordinate
end Chart558.Coord560
