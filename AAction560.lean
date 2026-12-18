import AMap560
import CycleMap560
namespace AAction560
open Chart558 Coord560 AMap560
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
theorem action (g n i : Nat) (hg : 7≤g) (hn : n=3*g+1) (hi : i≤n) :
    RF n (pow (GF n) (g-1) (RF n (G n i))) = CycleMap560.A n i := by
  have hb : RF n (G n i)≤n := by
    unfold G RF
    split <;> try omega
    all_goals split <;> try omega
    all_goals split <;> try omega
    all_goals split <;> try omega
    all_goals split <;> try omega
    all_goals split <;> try omega
    all_goals split <;> try omega
    all_goals split <;> omega
  have hpow := pow_form g (RF n (G n i)) (by omega) (by omega)
  rw [←hn] at hpow
  rw [hpow]
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ 10≤i ∧ i%3=0 ∨ 10≤i ∧ i%3=1 ∨ 10≤i ∧ i%3=2 by omega) with h|h|h|h|h|h|h|h|h|h|h|h|h
  · have p0 : G n (i) = (0) := by
      simp only [G,if_pos (show (i)=0 by omega),ite_true,ite_false] <;> omega
    have p1 : RF n (0) = (0) := by
      simp only [RF,if_pos (show (0)≤1 by omega),ite_true,ite_false] <;> omega
    have p2 : F g (0) = (0) := by
      simp only [F,if_pos (show (0)=0 by omega),ite_true,ite_false] <;> omega
    have p3 : RF n (0) = (0) := by
      simp only [RF,if_pos (show (0)≤1 by omega),ite_true,ite_false] <;> omega
    have p4 : CycleMap560.A n (i) = (0) := by
      simp only [CycleMap560.A,if_pos (show (i)=0 by omega),ite_true,ite_false] <;> omega
    rw [p0,p1,p2,p3,p4] <;> omega
  · have p0 : G n (i) = (n) := by
      simp only [G,if_neg (show ¬ ((i)=0) by omega),if_pos (show (i)=1 by omega),ite_true,ite_false] <;> omega
    have p1 : RF n (n) = (2) := by
      simp only [RF,if_neg (show ¬ ((n)≤1) by omega),if_neg (show ¬ ((n)<n) by omega),ite_true,ite_false] <;> omega
    have p2 : F g (2) = (n - (3)) := by
      simp only [F,if_neg (show ¬ ((2)=0) by omega),if_neg (show ¬ ((2)=1) by omega),if_pos (show (2)=2 by omega),ite_true,ite_false] <;> omega
    have p3 : RF n (n - (3)) = (n - (2)) := by
      simp only [RF,if_neg (show ¬ ((n - (3))≤1) by omega),if_pos (show (n - (3))<n by omega),ite_true,ite_false] <;> omega
    have p4 : CycleMap560.A n (i) = (n - (2)) := by
      simp only [CycleMap560.A,if_neg (show ¬ ((i)=0) by omega),if_pos (show (i)=1 by omega),ite_true,ite_false] <;> omega
    rw [p0,p1,p2,p3,p4] <;> omega
  · have p0 : G n (i) = (n - (2)) := by
      simp only [G,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_pos (show (i)=2 by omega),ite_true,ite_false] <;> omega
    have p1 : RF n (n - (2)) = (n - (1)) := by
      simp only [RF,if_neg (show ¬ ((n - (2))≤1) by omega),if_pos (show (n - (2))<n by omega),ite_true,ite_false] <;> omega
    have p2 : F g (n - (1)) = (n - (4)) := by
      simp only [F,if_neg (show ¬ ((n - (1))=0) by omega),if_neg (show ¬ ((n - (1))=1) by omega),if_neg (show ¬ ((n - (1))=2) by omega),if_neg (show ¬ ((n - (1))=3) by omega),if_neg (show ¬ ((n - (1))=4) by omega),if_neg (show ¬ ((n - (1))=5) by omega),if_neg (show ¬ ((n - (1))=7) by omega),if_pos (show (n - (1))%3=0 by omega),ite_true,ite_false] <;> omega
    have p3 : RF n (n - (4)) = (n - (3)) := by
      simp only [RF,if_neg (show ¬ ((n - (4))≤1) by omega),if_pos (show (n - (4))<n by omega),ite_true,ite_false] <;> omega
    have p4 : CycleMap560.A n (i) = (n - (3)) := by
      simp only [CycleMap560.A,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_pos (show (i)=2 by omega),ite_true,ite_false] <;> omega
    rw [p0,p1,p2,p3,p4] <;> omega
  · have p0 : G n (i) = (n - (1)) := by
      simp only [G,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_pos (show (i)=3 by omega),ite_true,ite_false] <;> omega
    have p1 : RF n (n - (1)) = (n) := by
      simp only [RF,if_neg (show ¬ ((n - (1))≤1) by omega),if_pos (show (n - (1))<n by omega),ite_true,ite_false] <;> omega
    have p2 : F g (n) = (n - (5)) := by
      simp only [F,if_neg (show ¬ ((n)=0) by omega),if_neg (show ¬ ((n)=1) by omega),if_neg (show ¬ ((n)=2) by omega),if_neg (show ¬ ((n)=3) by omega),if_neg (show ¬ ((n)=4) by omega),if_neg (show ¬ ((n)=5) by omega),if_neg (show ¬ ((n)=7) by omega),if_neg (show ¬ ((n)%3=0) by omega),if_pos (show (n)%3=1 by omega),ite_true,ite_false] <;> omega
    have p3 : RF n (n - (5)) = (n - (4)) := by
      simp only [RF,if_neg (show ¬ ((n - (5))≤1) by omega),if_pos (show (n - (5))<n by omega),ite_true,ite_false] <;> omega
    have p4 : CycleMap560.A n (i) = (n - (4)) := by
      simp only [CycleMap560.A,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_pos (show (i)=3 by omega),ite_true,ite_false] <;> omega
    rw [p0,p1,p2,p3,p4] <;> omega
  · have p0 : G n (i) = (2) := by
      simp only [G,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_pos (show (i)=4 by omega),ite_true,ite_false] <;> omega
    have p1 : RF n (2) = (3) := by
      simp only [RF,if_neg (show ¬ ((2)≤1) by omega),if_pos (show (2)<n by omega),ite_true,ite_false] <;> omega
    have p2 : F g (3) = (n - (1)) := by
      simp only [F,if_neg (show ¬ ((3)=0) by omega),if_neg (show ¬ ((3)=1) by omega),if_neg (show ¬ ((3)=2) by omega),if_pos (show (3)=3 by omega),ite_true,ite_false] <;> omega
    have p3 : RF n (n - (1)) = (n) := by
      simp only [RF,if_neg (show ¬ ((n - (1))≤1) by omega),if_pos (show (n - (1))<n by omega),ite_true,ite_false] <;> omega
    have p4 : CycleMap560.A n (i) = (n) := by
      simp only [CycleMap560.A,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_pos (show (i)=4 by omega),ite_true,ite_false] <;> omega
    rw [p0,p1,p2,p3,p4] <;> omega
  · have p0 : G n (i) = (1) := by
      simp only [G,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ ((i)=4) by omega),if_pos (show (i)=5 by omega),ite_true,ite_false] <;> omega
    have p1 : RF n (1) = (1) := by
      simp only [RF,if_pos (show (1)≤1 by omega),ite_true,ite_false] <;> omega
    have p2 : F g (1) = (n - (2)) := by
      simp only [F,if_neg (show ¬ ((1)=0) by omega),if_pos (show (1)=1 by omega),ite_true,ite_false] <;> omega
    have p3 : RF n (n - (2)) = (n - (1)) := by
      simp only [RF,if_neg (show ¬ ((n - (2))≤1) by omega),if_pos (show (n - (2))<n by omega),ite_true,ite_false] <;> omega
    have p4 : CycleMap560.A n (i) = (n - (1)) := by
      simp only [CycleMap560.A,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ ((i)=4) by omega),if_pos (show (i)=5 by omega),ite_true,ite_false] <;> omega
    rw [p0,p1,p2,p3,p4] <;> omega
  · have p0 : G n (i) = (i - (3)) := by
      simp only [G,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ ((i)=4) by omega),if_neg (show ¬ ((i)=5) by omega),ite_true,ite_false] <;> omega
    have p1 : RF n (i - (3)) = (i - (2)) := by
      simp only [RF,if_neg (show ¬ ((i - (3))≤1) by omega),if_pos (show (i - (3))<n by omega),ite_true,ite_false] <;> omega
    have p2 : F g (i - (2)) = (n) := by
      simp only [F,if_neg (show ¬ ((i - (2))=0) by omega),if_neg (show ¬ ((i - (2))=1) by omega),if_neg (show ¬ ((i - (2))=2) by omega),if_neg (show ¬ ((i - (2))=3) by omega),if_pos (show (i - (2))=4 by omega),ite_true,ite_false] <;> omega
    have p3 : RF n (n) = (2) := by
      simp only [RF,if_neg (show ¬ ((n)≤1) by omega),if_neg (show ¬ ((n)<n) by omega),ite_true,ite_false] <;> omega
    have p4 : CycleMap560.A n (i) = (i - (4)) := by
      simp only [CycleMap560.A,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ ((i)=4) by omega),if_neg (show ¬ ((i)=5) by omega),if_pos (show (i)≤8 by omega),ite_true,ite_false] <;> omega
    rw [p0,p1,p2,p3,p4] <;> omega
  · have p0 : G n (i) = (i - (3)) := by
      simp only [G,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ ((i)=4) by omega),if_neg (show ¬ ((i)=5) by omega),ite_true,ite_false] <;> omega
    have p1 : RF n (i - (3)) = (i - (2)) := by
      simp only [RF,if_neg (show ¬ ((i - (3))≤1) by omega),if_pos (show (i - (3))<n by omega),ite_true,ite_false] <;> omega
    have p2 : F g (i - (2)) = (2) := by
      simp only [F,if_neg (show ¬ ((i - (2))=0) by omega),if_neg (show ¬ ((i - (2))=1) by omega),if_neg (show ¬ ((i - (2))=2) by omega),if_neg (show ¬ ((i - (2))=3) by omega),if_neg (show ¬ ((i - (2))=4) by omega),if_pos (show (i - (2))=5 by omega),ite_true,ite_false] <;> omega
    have p3 : RF n (2) = (3) := by
      simp only [RF,if_neg (show ¬ ((2)≤1) by omega),if_pos (show (2)<n by omega),ite_true,ite_false] <;> omega
    have p4 : CycleMap560.A n (i) = (i - (4)) := by
      simp only [CycleMap560.A,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ ((i)=4) by omega),if_neg (show ¬ ((i)=5) by omega),if_pos (show (i)≤8 by omega),ite_true,ite_false] <;> omega
    rw [p0,p1,p2,p3,p4] <;> omega
  · have p0 : G n (i) = (i - (3)) := by
      simp only [G,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ ((i)=4) by omega),if_neg (show ¬ ((i)=5) by omega),ite_true,ite_false] <;> omega
    have p1 : RF n (i - (3)) = (i - (2)) := by
      simp only [RF,if_neg (show ¬ ((i - (3))≤1) by omega),if_pos (show (i - (3))<n by omega),ite_true,ite_false] <;> omega
    have p2 : F g (i - (2)) = (i - (5)) := by
      simp only [F,if_neg (show ¬ ((i - (2))=0) by omega),if_neg (show ¬ ((i - (2))=1) by omega),if_neg (show ¬ ((i - (2))=2) by omega),if_neg (show ¬ ((i - (2))=3) by omega),if_neg (show ¬ ((i - (2))=4) by omega),if_neg (show ¬ ((i - (2))=5) by omega),if_neg (show ¬ ((i - (2))=7) by omega),if_pos (show (i - (2))%3=0 by omega),ite_true,ite_false] <;> omega
    have p3 : RF n (i - (5)) = (i - (4)) := by
      simp only [RF,if_neg (show ¬ ((i - (5))≤1) by omega),if_pos (show (i - (5))<n by omega),ite_true,ite_false] <;> omega
    have p4 : CycleMap560.A n (i) = (i - (4)) := by
      simp only [CycleMap560.A,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ ((i)=4) by omega),if_neg (show ¬ ((i)=5) by omega),if_pos (show (i)≤8 by omega),ite_true,ite_false] <;> omega
    rw [p0,p1,p2,p3,p4] <;> omega
  · have p0 : G n (i) = (i - (3)) := by
      simp only [G,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ ((i)=4) by omega),if_neg (show ¬ ((i)=5) by omega),ite_true,ite_false] <;> omega
    have p1 : RF n (i - (3)) = (i - (2)) := by
      simp only [RF,if_neg (show ¬ ((i - (3))≤1) by omega),if_pos (show (i - (3))<n by omega),ite_true,ite_false] <;> omega
    have p2 : F g (i - (2)) = (1) := by
      simp only [F,if_neg (show ¬ ((i - (2))=0) by omega),if_neg (show ¬ ((i - (2))=1) by omega),if_neg (show ¬ ((i - (2))=2) by omega),if_neg (show ¬ ((i - (2))=3) by omega),if_neg (show ¬ ((i - (2))=4) by omega),if_neg (show ¬ ((i - (2))=5) by omega),if_pos (show (i - (2))=7 by omega),ite_true,ite_false] <;> omega
    have p3 : RF n (1) = (1) := by
      simp only [RF,if_pos (show (1)≤1 by omega),ite_true,ite_false] <;> omega
    have p4 : CycleMap560.A n (i) = (1) := by
      simp only [CycleMap560.A,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ ((i)=4) by omega),if_neg (show ¬ ((i)=5) by omega),if_neg (show ¬ ((i)≤8) by omega),if_pos (show (i)=9 by omega),ite_true,ite_false] <;> omega
    rw [p0,p1,p2,p3,p4] <;> omega
  · have p0 : G n (i) = (i - (3)) := by
      simp only [G,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ ((i)=4) by omega),if_neg (show ¬ ((i)=5) by omega),ite_true,ite_false] <;> omega
    have p1 : RF n (i - (3)) = (i - (2)) := by
      simp only [RF,if_neg (show ¬ ((i - (3))≤1) by omega),if_pos (show (i - (3))<n by omega),ite_true,ite_false] <;> omega
    have p2 : F g (i - (2)) = (i - (7)) := by
      simp only [F,if_neg (show ¬ ((i - (2))=0) by omega),if_neg (show ¬ ((i - (2))=1) by omega),if_neg (show ¬ ((i - (2))=2) by omega),if_neg (show ¬ ((i - (2))=3) by omega),if_neg (show ¬ ((i - (2))=4) by omega),if_neg (show ¬ ((i - (2))=5) by omega),if_neg (show ¬ ((i - (2))=7) by omega),if_neg (show ¬ ((i - (2))%3=0) by omega),if_pos (show (i - (2))%3=1 by omega),ite_true,ite_false] <;> omega
    have p3 : RF n (i - (7)) = (i - (6)) := by
      simp only [RF,if_neg (show ¬ ((i - (7))≤1) by omega),if_pos (show (i - (7))<n by omega),ite_true,ite_false] <;> omega
    have p4 : CycleMap560.A n (i) = (i - (6)) := by
      simp only [CycleMap560.A,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ ((i)=4) by omega),if_neg (show ¬ ((i)=5) by omega),if_neg (show ¬ ((i)≤8) by omega),if_neg (show ¬ ((i)=9) by omega),if_pos (show (i)%3=0 by omega),ite_true,ite_false] <;> omega
    rw [p0,p1,p2,p3,p4] <;> omega
  · have p0 : G n (i) = (i - (3)) := by
      simp only [G,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ ((i)=4) by omega),if_neg (show ¬ ((i)=5) by omega),ite_true,ite_false] <;> omega
    have p1 : RF n (i - (3)) = (i - (2)) := by
      simp only [RF,if_neg (show ¬ ((i - (3))≤1) by omega),if_pos (show (i - (3))<n by omega),ite_true,ite_false] <;> omega
    have p2 : F g (i - (2)) = (i - (6)) := by
      simp only [F,if_neg (show ¬ ((i - (2))=0) by omega),if_neg (show ¬ ((i - (2))=1) by omega),if_neg (show ¬ ((i - (2))=2) by omega),if_neg (show ¬ ((i - (2))=3) by omega),if_neg (show ¬ ((i - (2))=4) by omega),if_neg (show ¬ ((i - (2))=5) by omega),if_neg (show ¬ ((i - (2))=7) by omega),if_neg (show ¬ ((i - (2))%3=0) by omega),if_neg (show ¬ ((i - (2))%3=1) by omega),ite_true,ite_false] <;> omega
    have p3 : RF n (i - (6)) = (i - (5)) := by
      simp only [RF,if_neg (show ¬ ((i - (6))≤1) by omega),if_pos (show (i - (6))<n by omega),ite_true,ite_false] <;> omega
    have p4 : CycleMap560.A n (i) = (i - (5)) := by
      simp only [CycleMap560.A,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ ((i)=4) by omega),if_neg (show ¬ ((i)=5) by omega),if_neg (show ¬ ((i)≤8) by omega),if_neg (show ¬ ((i)=9) by omega),if_neg (show ¬ ((i)%3=0) by omega),if_pos (show (i)%3=1 by omega),ite_true,ite_false] <;> omega
    rw [p0,p1,p2,p3,p4] <;> omega
  · have p0 : G n (i) = (i - (3)) := by
      simp only [G,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ ((i)=4) by omega),if_neg (show ¬ ((i)=5) by omega),ite_true,ite_false] <;> omega
    have p1 : RF n (i - (3)) = (i - (2)) := by
      simp only [RF,if_neg (show ¬ ((i - (3))≤1) by omega),if_pos (show (i - (3))<n by omega),ite_true,ite_false] <;> omega
    have p2 : F g (i - (2)) = (i - (5)) := by
      simp only [F,if_neg (show ¬ ((i - (2))=0) by omega),if_neg (show ¬ ((i - (2))=1) by omega),if_neg (show ¬ ((i - (2))=2) by omega),if_neg (show ¬ ((i - (2))=3) by omega),if_neg (show ¬ ((i - (2))=4) by omega),if_neg (show ¬ ((i - (2))=5) by omega),if_neg (show ¬ ((i - (2))=7) by omega),if_pos (show (i - (2))%3=0 by omega),ite_true,ite_false] <;> omega
    have p3 : RF n (i - (5)) = (i - (4)) := by
      simp only [RF,if_neg (show ¬ ((i - (5))≤1) by omega),if_pos (show (i - (5))<n by omega),ite_true,ite_false] <;> omega
    have p4 : CycleMap560.A n (i) = (i - (4)) := by
      simp only [CycleMap560.A,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ ((i)=4) by omega),if_neg (show ¬ ((i)=5) by omega),if_neg (show ¬ ((i)≤8) by omega),if_neg (show ¬ ((i)=9) by omega),if_neg (show ¬ ((i)%3=0) by omega),if_neg (show ¬ ((i)%3=1) by omega),ite_true,ite_false] <;> omega
    rw [p0,p1,p2,p3,p4] <;> omega
#print axioms action
end AAction560
