import Coord560
import CycleMap560
namespace Coordinates562X
open Chart558 Coord560
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
private theorem case0 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=0) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 8) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_pos (show (i + 4)%9=4 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 8) = (i + 5) := by
    simp only [G,if_neg (show ¬ ((i + 8)=0) by omega),if_neg (show ¬ ((i + 8)=1) by omega),if_neg (show ¬ ((i + 8)=2) by omega),if_neg (show ¬ ((i + 8)=3) by omega),if_neg (show ¬ ((i + 8)=4) by omega),if_neg (show ¬ ((i + 8)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 5) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ (n-2≤(i + 5)) by omega),if_neg (show ¬ ((i + 5)%9=0) by omega),if_neg (show ¬ ((i + 5)%9=1) by omega),if_neg (show ¬ ((i + 5)%9=2) by omega),if_neg (show ¬ ((i + 5)%9=3) by omega),if_neg (show ¬ ((i + 5)%9=4) by omega),if_pos (show (i + 5)%9=5 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case1 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=1) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 6) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_pos (show (i + 4)%9=5 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 6) = (i + 3) := by
    simp only [G,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ ((i + 6)=4) by omega),if_neg (show ¬ ((i + 6)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 3) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_neg (show ¬ ((i + 3)%9=0) by omega),if_neg (show ¬ ((i + 3)%9=1) by omega),if_neg (show ¬ ((i + 3)%9=2) by omega),if_neg (show ¬ ((i + 3)%9=3) by omega),if_pos (show (i + 3)%9=4 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case2 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=2) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_pos (show (i + 4)%9=6 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_pos (show (i + 4)%9=6 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case3 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=3) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_neg (show ¬ ((i + 4)%9=6) by omega),if_pos (show (i + 4)%9=7 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_neg (show ¬ ((i + 4)%9=6) by omega),if_pos (show (i + 4)%9=7 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case4 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=4) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 9) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_neg (show ¬ ((i + 4)%9=6) by omega),if_neg (show ¬ ((i + 4)%9=7) by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 9) = (i + 6) := by
    simp only [G,if_neg (show ¬ ((i + 9)=0) by omega),if_neg (show ¬ ((i + 9)=1) by omega),if_neg (show ¬ ((i + 9)=2) by omega),if_neg (show ¬ ((i + 9)=3) by omega),if_neg (show ¬ ((i + 9)=4) by omega),if_neg (show ¬ ((i + 9)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 6) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ (n-2≤(i + 6)) by omega),if_neg (show ¬ ((i + 6)%9=0) by omega),if_pos (show (i + 6)%9=1 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case5 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=5) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_pos (show (i + 4)%9=0 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_pos (show (i + 4)%9=0 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case6 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=6) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 5) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_pos (show (i + 4)%9=1 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 5) = (i + 2) := by
    simp only [G,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ ((i + 5)=4) by omega),if_neg (show ¬ ((i + 5)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 2) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 2)=0) by omega),if_neg (show ¬ ((i + 2)=1) by omega),if_neg (show ¬ ((i + 2)=2) by omega),if_neg (show ¬ ((i + 2)=3) by omega),if_neg (show ¬ (n-2≤(i + 2)) by omega),if_neg (show ¬ ((i + 2)%9=0) by omega),if_neg (show ¬ ((i + 2)%9=1) by omega),if_neg (show ¬ ((i + 2)%9=2) by omega),if_neg (show ¬ ((i + 2)%9=3) by omega),if_neg (show ¬ ((i + 2)%9=4) by omega),if_neg (show ¬ ((i + 2)%9=5) by omega),if_neg (show ¬ ((i + 2)%9=6) by omega),if_neg (show ¬ ((i + 2)%9=7) by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case7 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=7) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_pos (show (i + 4)%9=2 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_pos (show (i + 4)%9=2 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case8 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=8) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_pos (show (i + 4)%9=3 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_pos (show (i + 4)%9=3 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case9 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=9) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 8) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_pos (show (i + 4)%9=4 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 8) = (i + 5) := by
    simp only [G,if_neg (show ¬ ((i + 8)=0) by omega),if_neg (show ¬ ((i + 8)=1) by omega),if_neg (show ¬ ((i + 8)=2) by omega),if_neg (show ¬ ((i + 8)=3) by omega),if_neg (show ¬ ((i + 8)=4) by omega),if_neg (show ¬ ((i + 8)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 5) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ (n-2≤(i + 5)) by omega),if_neg (show ¬ ((i + 5)%9=0) by omega),if_neg (show ¬ ((i + 5)%9=1) by omega),if_neg (show ¬ ((i + 5)%9=2) by omega),if_neg (show ¬ ((i + 5)%9=3) by omega),if_neg (show ¬ ((i + 5)%9=4) by omega),if_pos (show (i + 5)%9=5 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case10 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=10) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 6) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_pos (show (i + 4)%9=5 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 6) = (i + 3) := by
    simp only [G,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ ((i + 6)=4) by omega),if_neg (show ¬ ((i + 6)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 3) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_neg (show ¬ ((i + 3)%9=0) by omega),if_neg (show ¬ ((i + 3)%9=1) by omega),if_neg (show ¬ ((i + 3)%9=2) by omega),if_neg (show ¬ ((i + 3)%9=3) by omega),if_pos (show (i + 3)%9=4 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case11 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=11) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_pos (show (i + 4)%9=6 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_pos (show (i + 4)%9=6 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case12 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=12) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_neg (show ¬ ((i + 4)%9=6) by omega),if_pos (show (i + 4)%9=7 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_neg (show ¬ ((i + 4)%9=6) by omega),if_pos (show (i + 4)%9=7 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case13 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=13) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 9) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_neg (show ¬ ((i + 4)%9=6) by omega),if_neg (show ¬ ((i + 4)%9=7) by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 9) = (i + 6) := by
    simp only [G,if_neg (show ¬ ((i + 9)=0) by omega),if_neg (show ¬ ((i + 9)=1) by omega),if_neg (show ¬ ((i + 9)=2) by omega),if_neg (show ¬ ((i + 9)=3) by omega),if_neg (show ¬ ((i + 9)=4) by omega),if_neg (show ¬ ((i + 9)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 6) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ (n-2≤(i + 6)) by omega),if_neg (show ¬ ((i + 6)%9=0) by omega),if_pos (show (i + 6)%9=1 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case14 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=14) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_pos (show (i + 4)%9=0 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_pos (show (i + 4)%9=0 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case15 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=15) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 5) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_pos (show (i + 4)%9=1 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 5) = (i + 2) := by
    simp only [G,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ ((i + 5)=4) by omega),if_neg (show ¬ ((i + 5)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 2) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 2)=0) by omega),if_neg (show ¬ ((i + 2)=1) by omega),if_neg (show ¬ ((i + 2)=2) by omega),if_neg (show ¬ ((i + 2)=3) by omega),if_neg (show ¬ (n-2≤(i + 2)) by omega),if_neg (show ¬ ((i + 2)%9=0) by omega),if_neg (show ¬ ((i + 2)%9=1) by omega),if_neg (show ¬ ((i + 2)%9=2) by omega),if_neg (show ¬ ((i + 2)%9=3) by omega),if_neg (show ¬ ((i + 2)%9=4) by omega),if_neg (show ¬ ((i + 2)%9=5) by omega),if_neg (show ¬ ((i + 2)%9=6) by omega),if_neg (show ¬ ((i + 2)%9=7) by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case16 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=16) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_pos (show (i + 4)%9=2 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_pos (show (i + 4)%9=2 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case17 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=17) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_pos (show (i + 4)%9=3 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_pos (show (i + 4)%9=3 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case18 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=18) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 8) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_pos (show (i + 4)%9=4 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 8) = (i + 5) := by
    simp only [G,if_neg (show ¬ ((i + 8)=0) by omega),if_neg (show ¬ ((i + 8)=1) by omega),if_neg (show ¬ ((i + 8)=2) by omega),if_neg (show ¬ ((i + 8)=3) by omega),if_neg (show ¬ ((i + 8)=4) by omega),if_neg (show ¬ ((i + 8)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 5) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ (n-2≤(i + 5)) by omega),if_neg (show ¬ ((i + 5)%9=0) by omega),if_neg (show ¬ ((i + 5)%9=1) by omega),if_neg (show ¬ ((i + 5)%9=2) by omega),if_neg (show ¬ ((i + 5)%9=3) by omega),if_neg (show ¬ ((i + 5)%9=4) by omega),if_pos (show (i + 5)%9=5 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case19 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=19) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 6) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_pos (show (i + 4)%9=5 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 6) = (i + 3) := by
    simp only [G,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ ((i + 6)=4) by omega),if_neg (show ¬ ((i + 6)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 3) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_neg (show ¬ ((i + 3)%9=0) by omega),if_neg (show ¬ ((i + 3)%9=1) by omega),if_neg (show ¬ ((i + 3)%9=2) by omega),if_neg (show ¬ ((i + 3)%9=3) by omega),if_pos (show (i + 3)%9=4 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case20 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i=20) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_pos (show (i + 4)%9=6 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_pos (show (i + 4)%9=6 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case21 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+20=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_pos (show (i + 4)%9=6 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_pos (show (i + 4)%9=6 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case22 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+19=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_neg (show ¬ ((i + 4)%9=6) by omega),if_pos (show (i + 4)%9=7 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_neg (show ¬ ((i + 4)%9=6) by omega),if_pos (show (i + 4)%9=7 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case23 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+18=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 9) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_neg (show ¬ ((i + 4)%9=6) by omega),if_neg (show ¬ ((i + 4)%9=7) by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 9) = (i + 6) := by
    simp only [G,if_neg (show ¬ ((i + 9)=0) by omega),if_neg (show ¬ ((i + 9)=1) by omega),if_neg (show ¬ ((i + 9)=2) by omega),if_neg (show ¬ ((i + 9)=3) by omega),if_neg (show ¬ ((i + 9)=4) by omega),if_neg (show ¬ ((i + 9)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 6) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ (n-2≤(i + 6)) by omega),if_neg (show ¬ ((i + 6)%9=0) by omega),if_pos (show (i + 6)%9=1 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case24 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+17=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_pos (show (i + 4)%9=0 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_pos (show (i + 4)%9=0 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case25 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+16=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 5) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_pos (show (i + 4)%9=1 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 5) = (i + 2) := by
    simp only [G,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ ((i + 5)=4) by omega),if_neg (show ¬ ((i + 5)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 2) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 2)=0) by omega),if_neg (show ¬ ((i + 2)=1) by omega),if_neg (show ¬ ((i + 2)=2) by omega),if_neg (show ¬ ((i + 2)=3) by omega),if_neg (show ¬ (n-2≤(i + 2)) by omega),if_neg (show ¬ ((i + 2)%9=0) by omega),if_neg (show ¬ ((i + 2)%9=1) by omega),if_neg (show ¬ ((i + 2)%9=2) by omega),if_neg (show ¬ ((i + 2)%9=3) by omega),if_neg (show ¬ ((i + 2)%9=4) by omega),if_neg (show ¬ ((i + 2)%9=5) by omega),if_neg (show ¬ ((i + 2)%9=6) by omega),if_neg (show ¬ ((i + 2)%9=7) by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case26 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+15=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_pos (show (i + 4)%9=2 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_pos (show (i + 4)%9=2 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case27 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+14=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_pos (show (i + 4)%9=3 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_pos (show (i + 4)%9=3 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case28 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+13=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 8) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_pos (show (i + 4)%9=4 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 8) = (i + 5) := by
    simp only [G,if_neg (show ¬ ((i + 8)=0) by omega),if_neg (show ¬ ((i + 8)=1) by omega),if_neg (show ¬ ((i + 8)=2) by omega),if_neg (show ¬ ((i + 8)=3) by omega),if_neg (show ¬ ((i + 8)=4) by omega),if_neg (show ¬ ((i + 8)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 5) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ (n-2≤(i + 5)) by omega),if_neg (show ¬ ((i + 5)%9=0) by omega),if_neg (show ¬ ((i + 5)%9=1) by omega),if_neg (show ¬ ((i + 5)%9=2) by omega),if_neg (show ¬ ((i + 5)%9=3) by omega),if_neg (show ¬ ((i + 5)%9=4) by omega),if_pos (show (i + 5)%9=5 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case29 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+12=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 6) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_pos (show (i + 4)%9=5 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 6) = (i + 3) := by
    simp only [G,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ ((i + 6)=4) by omega),if_neg (show ¬ ((i + 6)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 3) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_neg (show ¬ ((i + 3)%9=0) by omega),if_neg (show ¬ ((i + 3)%9=1) by omega),if_neg (show ¬ ((i + 3)%9=2) by omega),if_neg (show ¬ ((i + 3)%9=3) by omega),if_pos (show (i + 3)%9=4 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case30 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+11=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_pos (show (i + 4)%9=6 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_pos (show (i + 4)%9=6 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case31 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+10=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_neg (show ¬ ((i + 4)%9=6) by omega),if_pos (show (i + 4)%9=7 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_neg (show ¬ ((i + 4)%9=6) by omega),if_pos (show (i + 4)%9=7 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case32 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+9=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 9) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_neg (show ¬ ((i + 4)%9=6) by omega),if_neg (show ¬ ((i + 4)%9=7) by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 9) = (i + 6) := by
    simp only [G,if_neg (show ¬ ((i + 9)=0) by omega),if_neg (show ¬ ((i + 9)=1) by omega),if_neg (show ¬ ((i + 9)=2) by omega),if_neg (show ¬ ((i + 9)=3) by omega),if_neg (show ¬ ((i + 9)=4) by omega),if_neg (show ¬ ((i + 9)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 6) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ (n-2≤(i + 6)) by omega),if_neg (show ¬ ((i + 6)%9=0) by omega),if_pos (show (i + 6)%9=1 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case33 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+8=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_pos (show (i + 4)%9=0 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_pos (show (i + 4)%9=0 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case34 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+7=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 5) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_pos (show (i + 4)%9=1 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 5) = (i + 2) := by
    simp only [G,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ ((i + 5)=4) by omega),if_neg (show ¬ ((i + 5)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 2) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 2)=0) by omega),if_neg (show ¬ ((i + 2)=1) by omega),if_neg (show ¬ ((i + 2)=2) by omega),if_neg (show ¬ ((i + 2)=3) by omega),if_neg (show ¬ (n-2≤(i + 2)) by omega),if_neg (show ¬ ((i + 2)%9=0) by omega),if_neg (show ¬ ((i + 2)%9=1) by omega),if_neg (show ¬ ((i + 2)%9=2) by omega),if_neg (show ¬ ((i + 2)%9=3) by omega),if_neg (show ¬ ((i + 2)%9=4) by omega),if_neg (show ¬ ((i + 2)%9=5) by omega),if_neg (show ¬ ((i + 2)%9=6) by omega),if_neg (show ¬ ((i + 2)%9=7) by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case35 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+6=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 8 - (n)) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_pos (show n-2≤(i + 4) by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 8 - (n)) = (n - (2)) := by
    simp only [G,if_neg (show ¬ ((i + 8 - (n))=0) by omega),if_neg (show ¬ ((i + 8 - (n))=1) by omega),if_pos (show (i + 8 - (n))=2 by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (n - (2)) = (2) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((n - (2))=0) by omega),if_neg (show ¬ ((n - (2))=1) by omega),if_neg (show ¬ ((n - (2))=2) by omega),if_neg (show ¬ ((n - (2))=3) by omega),if_pos (show n-2≤(n - (2)) by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (2) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_neg (show ¬ ((i + 6)<n) by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case36 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+5=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 8 - (n)) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_pos (show n-2≤(i + 4) by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 8 - (n)) = (n - (1)) := by
    simp only [G,if_neg (show ¬ ((i + 8 - (n))=0) by omega),if_neg (show ¬ ((i + 8 - (n))=1) by omega),if_neg (show ¬ ((i + 8 - (n))=2) by omega),if_pos (show (i + 8 - (n))=3 by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (n - (1)) = (3) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((n - (1))=0) by omega),if_neg (show ¬ ((n - (1))=1) by omega),if_neg (show ¬ ((n - (1))=2) by omega),if_neg (show ¬ ((n - (1))=3) by omega),if_pos (show n-2≤(n - (1)) by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (2) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)+3≤n) by omega),if_pos (show (i + 3)+2=n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (2) = (3) := by
    simp only [RF,if_neg (show ¬ ((2)≤1) by omega),if_pos (show (2)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case37 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+4=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (2) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_neg (show ¬ ((i + 2)<n-2) by omega),if_pos (show (i + 2)=n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (2) = (1) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((2)=0) by omega),if_neg (show ¬ ((2)=1) by omega),if_pos (show (2)=2 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (1) = (n) := by
    simp only [G,if_neg (show ¬ ((1)=0) by omega),if_pos (show (1)=1 by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (n) = (4) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((n)=0) by omega),if_neg (show ¬ ((n)=1) by omega),if_neg (show ¬ ((n)=2) by omega),if_neg (show ¬ ((n)=3) by omega),if_pos (show n-2≤(n) by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (3) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)+3≤n) by omega),if_neg (show ¬ ((i + 3)+2=n) by omega),if_pos (show (i + 3)+1=n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (3) = (4) := by
    simp only [RF,if_neg (show ¬ ((3)≤1) by omega),if_pos (show (3)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case38 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+3=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (n) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_neg (show ¬ ((i + 2)<n-2) by omega),if_neg (show ¬ ((i + 2)=n-2) by omega),if_pos (show (i + 2)=n-1 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (n) = (4) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((n)=0) by omega),if_neg (show ¬ ((n)=1) by omega),if_neg (show ¬ ((n)=2) by omega),if_neg (show ¬ ((n)=3) by omega),if_pos (show n-2≤(n) by omega),ite_true,ite_false] <;> omega
  have x3 : G n (4) = (2) := by
    simp only [G,if_neg (show ¬ ((4)=0) by omega),if_neg (show ¬ ((4)=1) by omega),if_neg (show ¬ ((4)=2) by omega),if_neg (show ¬ ((4)=3) by omega),if_pos (show (4)=4 by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (2) = (1) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((2)=0) by omega),if_neg (show ¬ ((2)=1) by omega),if_pos (show (2)=2 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (1) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)+3≤n) by omega),if_neg (show ¬ ((i + 3)+2=n) by omega),if_neg (show ¬ ((i + 3)+1=n) by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (1) = (1) := by
    simp only [RF,if_pos (show (1)≤1 by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case39 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+2=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (0) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_neg (show ¬ ((i)+2<n) by omega),if_pos (show (i)+2=n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (0) = (1) := by
    simp only [U,if_pos (show (0)=0 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (1) = (6) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((1)=0) by omega),if_pos (show (1)=1 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (6) = (3) := by
    simp only [G,if_neg (show ¬ ((6)=0) by omega),if_neg (show ¬ ((6)=1) by omega),if_neg (show ¬ ((6)=2) by omega),if_neg (show ¬ ((6)=3) by omega),if_neg (show ¬ ((6)=4) by omega),if_neg (show ¬ ((6)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (3) = (5) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((3)=0) by omega),if_neg (show ¬ ((3)=1) by omega),if_neg (show ¬ ((3)=2) by omega),if_pos (show (3)=3 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (2) := by
    simp only [Y,if_neg (show ¬ ((i)<n-2) by omega),if_pos (show (i)=n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (2) = (4) := by
    simp only [GF,if_neg (show ¬ ((2)=0) by omega),if_neg (show ¬ ((2)=1) by omega),if_pos (show (2)=2 by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (4) = (5) := by
    simp only [RF,if_neg (show ¬ ((4)≤1) by omega),if_pos (show (4)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case40 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+1=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (1) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_neg (show ¬ ((i)+2<n) by omega),if_neg (show ¬ ((i)+2=n) by omega),if_pos (show (i)+1=n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (1) = (3) := by
    simp only [U,if_neg (show ¬ ((1)=0) by omega),if_pos (show (1)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (3) = (5) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((3)=0) by omega),if_neg (show ¬ ((3)=1) by omega),if_neg (show ¬ ((3)=2) by omega),if_pos (show (3)=3 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (5) = (1) := by
    simp only [G,if_neg (show ¬ ((5)=0) by omega),if_neg (show ¬ ((5)=1) by omega),if_neg (show ¬ ((5)=2) by omega),if_neg (show ¬ ((5)=3) by omega),if_neg (show ¬ ((5)=4) by omega),if_pos (show (5)=5 by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (1) = (6) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((1)=0) by omega),if_pos (show (1)=1 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (1) := by
    simp only [Y,if_neg (show ¬ ((i)<n-2) by omega),if_neg (show ¬ ((i)=n-2) by omega),if_pos (show (i)=n-1 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (1) = (5) := by
    simp only [GF,if_neg (show ¬ ((1)=0) by omega),if_pos (show (1)=1 by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (5) = (6) := by
    simp only [RF,if_neg (show ¬ ((5)≤1) by omega),if_pos (show (5)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case41 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : i+0=n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_neg (show ¬ ((i)+2<n) by omega),if_neg (show ¬ ((i)+2=n) by omega),if_neg (show ¬ ((i)+1=n) by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i) = (0) := by
    simp only [U,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)<n-2) by omega),if_neg (show ¬ ((i)=n-2) by omega),if_neg (show ¬ ((i)=n-1) by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (0) = (0) := by
    simp only [CycleMap560.B,if_pos (show (0)=0 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (0) = (0) := by
    simp only [G,if_pos (show (0)=0 by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (0) = (0) := by
    simp only [CycleMap560.B,if_pos (show (0)=0 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (0) := by
    simp only [Y,if_neg (show ¬ ((i)<n-2) by omega),if_neg (show ¬ ((i)=n-2) by omega),if_neg (show ¬ ((i)=n-1) by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (0) = (0) := by
    simp only [GF,if_pos (show (0)=0 by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (0) = (0) := by
    simp only [RF,if_pos (show (0)≤1 by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case42 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : 21≤i ∧ i+21≤n ∧ i%9=0) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 8) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_pos (show (i + 4)%9=4 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 8) = (i + 5) := by
    simp only [G,if_neg (show ¬ ((i + 8)=0) by omega),if_neg (show ¬ ((i + 8)=1) by omega),if_neg (show ¬ ((i + 8)=2) by omega),if_neg (show ¬ ((i + 8)=3) by omega),if_neg (show ¬ ((i + 8)=4) by omega),if_neg (show ¬ ((i + 8)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 5) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ (n-2≤(i + 5)) by omega),if_neg (show ¬ ((i + 5)%9=0) by omega),if_neg (show ¬ ((i + 5)%9=1) by omega),if_neg (show ¬ ((i + 5)%9=2) by omega),if_neg (show ¬ ((i + 5)%9=3) by omega),if_neg (show ¬ ((i + 5)%9=4) by omega),if_pos (show (i + 5)%9=5 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case43 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : 21≤i ∧ i+21≤n ∧ i%9=1) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 6) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_pos (show (i + 4)%9=5 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 6) = (i + 3) := by
    simp only [G,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ ((i + 6)=4) by omega),if_neg (show ¬ ((i + 6)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 3) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_neg (show ¬ ((i + 3)%9=0) by omega),if_neg (show ¬ ((i + 3)%9=1) by omega),if_neg (show ¬ ((i + 3)%9=2) by omega),if_neg (show ¬ ((i + 3)%9=3) by omega),if_pos (show (i + 3)%9=4 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case44 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : 21≤i ∧ i+21≤n ∧ i%9=2) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_pos (show (i + 4)%9=6 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_pos (show (i + 4)%9=6 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case45 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : 21≤i ∧ i+21≤n ∧ i%9=3) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_neg (show ¬ ((i + 4)%9=6) by omega),if_pos (show (i + 4)%9=7 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_neg (show ¬ ((i + 4)%9=6) by omega),if_pos (show (i + 4)%9=7 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case46 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : 21≤i ∧ i+21≤n ∧ i%9=4) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 9) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_neg (show ¬ ((i + 4)%9=3) by omega),if_neg (show ¬ ((i + 4)%9=4) by omega),if_neg (show ¬ ((i + 4)%9=5) by omega),if_neg (show ¬ ((i + 4)%9=6) by omega),if_neg (show ¬ ((i + 4)%9=7) by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 9) = (i + 6) := by
    simp only [G,if_neg (show ¬ ((i + 9)=0) by omega),if_neg (show ¬ ((i + 9)=1) by omega),if_neg (show ¬ ((i + 9)=2) by omega),if_neg (show ¬ ((i + 9)=3) by omega),if_neg (show ¬ ((i + 9)=4) by omega),if_neg (show ¬ ((i + 9)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 6) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ (n-2≤(i + 6)) by omega),if_neg (show ¬ ((i + 6)%9=0) by omega),if_pos (show (i + 6)%9=1 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case47 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : 21≤i ∧ i+21≤n ∧ i%9=5) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_pos (show (i + 4)%9=0 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_pos (show (i + 4)%9=0 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case48 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : 21≤i ∧ i+21≤n ∧ i%9=6) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 5) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_pos (show (i + 4)%9=1 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 5) = (i + 2) := by
    simp only [G,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ ((i + 5)=4) by omega),if_neg (show ¬ ((i + 5)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 2) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 2)=0) by omega),if_neg (show ¬ ((i + 2)=1) by omega),if_neg (show ¬ ((i + 2)=2) by omega),if_neg (show ¬ ((i + 2)=3) by omega),if_neg (show ¬ (n-2≤(i + 2)) by omega),if_neg (show ¬ ((i + 2)%9=0) by omega),if_neg (show ¬ ((i + 2)%9=1) by omega),if_neg (show ¬ ((i + 2)%9=2) by omega),if_neg (show ¬ ((i + 2)%9=3) by omega),if_neg (show ¬ ((i + 2)%9=4) by omega),if_neg (show ¬ ((i + 2)%9=5) by omega),if_neg (show ¬ ((i + 2)%9=6) by omega),if_neg (show ¬ ((i + 2)%9=7) by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case49 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : 21≤i ∧ i+21≤n ∧ i%9=7) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_pos (show (i + 4)%9=2 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_pos (show (i + 4)%9=2 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
private theorem case50 (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) (h : 21≤i ∧ i+21≤n ∧ i%9=8) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i))))) = (RF n (GF n (Y n i))) := by
  have x0 : rot n 2 (i) = (i + 2) := by
    rw [rot2 n (i) (by omega) (by omega)]
    simp only [if_pos (show (i)+2<n by omega),ite_true,ite_false] <;> omega
  have x1 : U n (i + 2) = (i + 4) := by
    simp only [U,if_neg (show ¬ ((i + 2)=0) by omega),if_pos (show (i + 2)<n-2 by omega),ite_true,ite_false] <;> omega
  have x2 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_pos (show (i + 4)%9=3 by omega),ite_true,ite_false] <;> omega
  have x3 : G n (i + 7) = (i + 4) := by
    simp only [G,if_neg (show ¬ ((i + 7)=0) by omega),if_neg (show ¬ ((i + 7)=1) by omega),if_neg (show ¬ ((i + 7)=2) by omega),if_neg (show ¬ ((i + 7)=3) by omega),if_neg (show ¬ ((i + 7)=4) by omega),if_neg (show ¬ ((i + 7)=5) by omega),ite_true,ite_false] <;> omega
  have x4 : CycleMap560.B n (i + 4) = (i + 7) := by
    simp only [CycleMap560.B,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ (n-2≤(i + 4)) by omega),if_neg (show ¬ ((i + 4)%9=0) by omega),if_neg (show ¬ ((i + 4)%9=1) by omega),if_neg (show ¬ ((i + 4)%9=2) by omega),if_pos (show (i + 4)%9=3 by omega),ite_true,ite_false] <;> omega
  have y0 : Y n (i) = (i + 3) := by
    simp only [Y,if_pos (show (i)<n-2 by omega),ite_true,ite_false] <;> omega
  have y1 : GF n (i + 3) = (i + 6) := by
    simp only [GF,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_pos (show (i + 3)+3≤n by omega),ite_true,ite_false] <;> omega
  have y2 : RF n (i + 6) = (i + 7) := by
    simp only [RF,if_neg (show ¬ ((i + 6)≤1) by omega),if_pos (show (i + 6)<n by omega),ite_true,ite_false] <;> omega
  rw [x0,x1,x2,x3,x4,y0,y1,y2] <;> omega
theorem checked_large (n i : Nat) (hn : 58≤n) (hm : n%9=4) (hi : i≤n) : (CycleMap560.B n (G n (CycleMap560.B n (U n (rot n 2 i)))))=(RF n (GF n (Y n i))) := by
  by_cases hsmall : i<21
  · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 by omega) with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · exact case0 n i hn hm hi h
    · exact case1 n i hn hm hi h
    · exact case2 n i hn hm hi h
    · exact case3 n i hn hm hi h
    · exact case4 n i hn hm hi h
    · exact case5 n i hn hm hi h
    · exact case6 n i hn hm hi h
    · exact case7 n i hn hm hi h
    · exact case8 n i hn hm hi h
    · exact case9 n i hn hm hi h
    · exact case10 n i hn hm hi h
    · exact case11 n i hn hm hi h
    · exact case12 n i hn hm hi h
    · exact case13 n i hn hm hi h
    · exact case14 n i hn hm hi h
    · exact case15 n i hn hm hi h
    · exact case16 n i hn hm hi h
    · exact case17 n i hn hm hi h
    · exact case18 n i hn hm hi h
    · exact case19 n i hn hm hi h
    · exact case20 n i hn hm hi h
  · by_cases hedge : i+21>n
    · rcases (show i+20=n ∨ i+19=n ∨ i+18=n ∨ i+17=n ∨ i+16=n ∨ i+15=n ∨ i+14=n ∨ i+13=n ∨ i+12=n ∨ i+11=n ∨ i+10=n ∨ i+9=n ∨ i+8=n ∨ i+7=n ∨ i+6=n ∨ i+5=n ∨ i+4=n ∨ i+3=n ∨ i+2=n ∨ i+1=n ∨ i+0=n by omega) with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
      · exact case21 n i hn hm hi h
      · exact case22 n i hn hm hi h
      · exact case23 n i hn hm hi h
      · exact case24 n i hn hm hi h
      · exact case25 n i hn hm hi h
      · exact case26 n i hn hm hi h
      · exact case27 n i hn hm hi h
      · exact case28 n i hn hm hi h
      · exact case29 n i hn hm hi h
      · exact case30 n i hn hm hi h
      · exact case31 n i hn hm hi h
      · exact case32 n i hn hm hi h
      · exact case33 n i hn hm hi h
      · exact case34 n i hn hm hi h
      · exact case35 n i hn hm hi h
      · exact case36 n i hn hm hi h
      · exact case37 n i hn hm hi h
      · exact case38 n i hn hm hi h
      · exact case39 n i hn hm hi h
      · exact case40 n i hn hm hi h
      · exact case41 n i hn hm hi h
    · rcases (show 21≤i ∧ i+21≤n ∧ i%9=0 ∨ 21≤i ∧ i+21≤n ∧ i%9=1 ∨ 21≤i ∧ i+21≤n ∧ i%9=2 ∨ 21≤i ∧ i+21≤n ∧ i%9=3 ∨ 21≤i ∧ i+21≤n ∧ i%9=4 ∨ 21≤i ∧ i+21≤n ∧ i%9=5 ∨ 21≤i ∧ i+21≤n ∧ i%9=6 ∨ 21≤i ∧ i+21≤n ∧ i%9=7 ∨ 21≤i ∧ i+21≤n ∧ i%9=8 by omega) with h|h|h|h|h|h|h|h|h
      · exact case42 n i hn hm hi h
      · exact case43 n i hn hm hi h
      · exact case44 n i hn hm hi h
      · exact case45 n i hn hm hi h
      · exact case46 n i hn hm hi h
      · exact case47 n i hn hm hi h
      · exact case48 n i hn hm hi h
      · exact case49 n i hn hm hi h
      · exact case50 n i hn hm hi h
theorem checked (h i : Nat) (hh:1≤h) (hi:i≤18*h+4) :
    (CycleMap560.B (18*h+4) (G (18*h+4) (CycleMap560.B (18*h+4) (U (18*h+4) (rot (18*h+4) 2 i))))) =
    (RF (18*h+4) (GF (18*h+4) (Y (18*h+4) i))) := by
  by_cases ht : h=1
  · subst h
    have E : ∀ i : Fin 23, (CycleMap560.B 22 (G 22 (CycleMap560.B 22 (U 22 (rot 22 2 i.val))))) = (RF 22 (GF 22 (Y 22 i.val))) := by decide +kernel
    exact E ⟨i,by omega⟩
  by_cases ht : h=2
  · subst h
    have E : ∀ i : Fin 41, (CycleMap560.B 40 (G 40 (CycleMap560.B 40 (U 40 (rot 40 2 i.val))))) = (RF 40 (GF 40 (Y 40 i.val))) := by decide +kernel
    exact E ⟨i,by omega⟩
  exact checked_large _ _ (by omega) (by omega) hi
#print axioms checked
end Coordinates562X
