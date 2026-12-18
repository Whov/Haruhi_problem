import Std
namespace CycleMap560
def A (n i : Nat) : Nat :=
  if i=0 then 0 else if i=1 then n-2 else if i=2 then n-3 else if i=3 then n-4
  else if i=4 then n else if i=5 then n-1 else if i≤8 then i-4 else if i=9 then 1
  else if i%3=0 then i-6 else if i%3=1 then i-5 else i-4

def B (n i : Nat) : Nat :=
  if i=0 then 0 else if i=1 then 6 else if i=2 then 1 else if i=3 then 5 else if n-2≤i then i-(n-4)
  else if i%9=0 then i+3 else if i%9=1 then i+1 else if i%9=2 then i+3
  else if i%9=3 then i+3 else if i%9=4 then i+4 else if i%9=5 then i+2
  else if i%9=6 then i+3 else if i%9=7 then i+3 else i+5

abbrev small (i : Nat) : Prop := 4≤i ∧ (i%9=4 ∨ i%9=8)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
private theorem try0 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i=0) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (0) := by
      simp only [B,if_pos (show (i)=0 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (0) = (0) := by
      simp only [B,if_pos (show (0)=0 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (0) = (0) := by
      simp only [A,if_pos (show (0)=0 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try1 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i=1) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (6) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_pos (show (i)=1 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (6) = (9) := by
      simp only [B,if_neg (show ¬ ((6)=0) by omega),if_neg (show ¬ ((6)=1) by omega),if_neg (show ¬ ((6)=2) by omega),if_neg (show ¬ ((6)=3) by omega),if_neg (show ¬ (n-2≤(6)) by omega),if_neg (show ¬ ((6)%9=0) by omega),if_neg (show ¬ ((6)%9=1) by omega),if_neg (show ¬ ((6)%9=2) by omega),if_neg (show ¬ ((6)%9=3) by omega),if_neg (show ¬ ((6)%9=4) by omega),if_neg (show ¬ ((6)%9=5) by omega),if_pos (show (6)%9=6 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (9) = (1) := by
      simp only [A,if_neg (show ¬ ((9)=0) by omega),if_neg (show ¬ ((9)=1) by omega),if_neg (show ¬ ((9)=2) by omega),if_neg (show ¬ ((9)=3) by omega),if_neg (show ¬ ((9)=4) by omega),if_neg (show ¬ ((9)=5) by omega),if_neg (show ¬ ((9)≤8) by omega),if_pos (show (9)=9 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try2 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i=2) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (1) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_pos (show (i)=2 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (1) = (6) := by
      simp only [B,if_neg (show ¬ ((1)=0) by omega),if_pos (show (1)=1 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (6) = (2) := by
      simp only [A,if_neg (show ¬ ((6)=0) by omega),if_neg (show ¬ ((6)=1) by omega),if_neg (show ¬ ((6)=2) by omega),if_neg (show ¬ ((6)=3) by omega),if_neg (show ¬ ((6)=4) by omega),if_neg (show ¬ ((6)=5) by omega),if_pos (show (6)≤8 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try3 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i=3) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (5) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_pos (show (i)=3 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (5) = (7) := by
      simp only [B,if_neg (show ¬ ((5)=0) by omega),if_neg (show ¬ ((5)=1) by omega),if_neg (show ¬ ((5)=2) by omega),if_neg (show ¬ ((5)=3) by omega),if_neg (show ¬ (n-2≤(5)) by omega),if_neg (show ¬ ((5)%9=0) by omega),if_neg (show ¬ ((5)%9=1) by omega),if_neg (show ¬ ((5)%9=2) by omega),if_neg (show ¬ ((5)%9=3) by omega),if_neg (show ¬ ((5)%9=4) by omega),if_pos (show (5)%9=5 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (7) = (3) := by
      simp only [A,if_neg (show ¬ ((7)=0) by omega),if_neg (show ¬ ((7)=1) by omega),if_neg (show ¬ ((7)=2) by omega),if_neg (show ¬ ((7)=3) by omega),if_neg (show ¬ ((7)=4) by omega),if_neg (show ¬ ((7)=5) by omega),if_pos (show (7)≤8 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try4 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i=4) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : small i := by exact ⟨by omega, by omega⟩
    have p0 : B n (i) = (i + 4) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_neg (show ¬ ((i)%9=3) by omega),if_pos (show (i)%9=4 by omega),ite_true,ite_false] <;> omega
    have p1 : A n (i + 4) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ ((i + 4)=4) by omega),if_neg (show ¬ ((i + 4)=5) by omega),if_pos (show (i + 4)≤8 by omega),ite_true,ite_false] <;> omega
    simp only [if_pos sh,p0,p1] <;> omega
private theorem try5 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i=5) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 2) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_neg (show ¬ ((i)%9=3) by omega),if_neg (show ¬ ((i)%9=4) by omega),if_pos (show (i)%9=5 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 2) = (i + 5) := by
      simp only [B,if_neg (show ¬ ((i + 2)=0) by omega),if_neg (show ¬ ((i + 2)=1) by omega),if_neg (show ¬ ((i + 2)=2) by omega),if_neg (show ¬ ((i + 2)=3) by omega),if_neg (show ¬ (n-2≤(i + 2)) by omega),if_neg (show ¬ ((i + 2)%9=0) by omega),if_neg (show ¬ ((i + 2)%9=1) by omega),if_neg (show ¬ ((i + 2)%9=2) by omega),if_neg (show ¬ ((i + 2)%9=3) by omega),if_neg (show ¬ ((i + 2)%9=4) by omega),if_neg (show ¬ ((i + 2)%9=5) by omega),if_neg (show ¬ ((i + 2)%9=6) by omega),if_pos (show (i + 2)%9=7 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 5) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ ((i + 5)=4) by omega),if_neg (show ¬ ((i + 5)=5) by omega),if_neg (show ¬ ((i + 5)≤8) by omega),if_neg (show ¬ ((i + 5)=9) by omega),if_neg (show ¬ ((i + 5)%3=0) by omega),if_pos (show (i + 5)%3=1 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try6 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i=6) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 3) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_neg (show ¬ ((i)%9=3) by omega),if_neg (show ¬ ((i)%9=4) by omega),if_neg (show ¬ ((i)%9=5) by omega),if_pos (show (i)%9=6 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 3) = (i + 6) := by
      simp only [B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_pos (show (i + 3)%9=0 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 6) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ ((i + 6)=4) by omega),if_neg (show ¬ ((i + 6)=5) by omega),if_neg (show ¬ ((i + 6)≤8) by omega),if_neg (show ¬ ((i + 6)=9) by omega),if_pos (show (i + 6)%3=0 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try7 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i=7) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 3) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_neg (show ¬ ((i)%9=3) by omega),if_neg (show ¬ ((i)%9=4) by omega),if_neg (show ¬ ((i)%9=5) by omega),if_neg (show ¬ ((i)%9=6) by omega),if_pos (show (i)%9=7 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 3) = (i + 4) := by
      simp only [B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_neg (show ¬ ((i + 3)%9=0) by omega),if_pos (show (i + 3)%9=1 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 4) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ ((i + 4)=4) by omega),if_neg (show ¬ ((i + 4)=5) by omega),if_neg (show ¬ ((i + 4)≤8) by omega),if_neg (show ¬ ((i + 4)=9) by omega),if_neg (show ¬ ((i + 4)%3=0) by omega),if_neg (show ¬ ((i + 4)%3=1) by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try8 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i=8) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : small i := by exact ⟨by omega, by omega⟩
    have p0 : B n (i) = (i + 5) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_neg (show ¬ ((i)%9=3) by omega),if_neg (show ¬ ((i)%9=4) by omega),if_neg (show ¬ ((i)%9=5) by omega),if_neg (show ¬ ((i)%9=6) by omega),if_neg (show ¬ ((i)%9=7) by omega),ite_true,ite_false] <;> omega
    have p1 : A n (i + 5) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ ((i + 5)=4) by omega),if_neg (show ¬ ((i + 5)=5) by omega),if_neg (show ¬ ((i + 5)≤8) by omega),if_neg (show ¬ ((i + 5)=9) by omega),if_neg (show ¬ ((i + 5)%3=0) by omega),if_pos (show (i + 5)%3=1 by omega),ite_true,ite_false] <;> omega
    simp only [if_pos sh,p0,p1] <;> omega
private theorem try9 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i=9) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 3) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_pos (show (i)%9=0 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 3) = (i + 6) := by
      simp only [B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_neg (show ¬ ((i + 3)%9=0) by omega),if_neg (show ¬ ((i + 3)%9=1) by omega),if_neg (show ¬ ((i + 3)%9=2) by omega),if_pos (show (i + 3)%9=3 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 6) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ ((i + 6)=4) by omega),if_neg (show ¬ ((i + 6)=5) by omega),if_neg (show ¬ ((i + 6)≤8) by omega),if_neg (show ¬ ((i + 6)=9) by omega),if_pos (show (i + 6)%3=0 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try10 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i+11=n) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 3) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_pos (show (i)%9=2 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 3) = (i + 5) := by
      simp only [B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_neg (show ¬ ((i + 3)%9=0) by omega),if_neg (show ¬ ((i + 3)%9=1) by omega),if_neg (show ¬ ((i + 3)%9=2) by omega),if_neg (show ¬ ((i + 3)%9=3) by omega),if_neg (show ¬ ((i + 3)%9=4) by omega),if_pos (show (i + 3)%9=5 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 5) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ ((i + 5)=4) by omega),if_neg (show ¬ ((i + 5)=5) by omega),if_neg (show ¬ ((i + 5)≤8) by omega),if_neg (show ¬ ((i + 5)=9) by omega),if_neg (show ¬ ((i + 5)%3=0) by omega),if_pos (show (i + 5)%3=1 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try11 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i+10=n) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 3) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_pos (show (i)%9=3 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 3) = (i + 6) := by
      simp only [B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_neg (show ¬ ((i + 3)%9=0) by omega),if_neg (show ¬ ((i + 3)%9=1) by omega),if_neg (show ¬ ((i + 3)%9=2) by omega),if_neg (show ¬ ((i + 3)%9=3) by omega),if_neg (show ¬ ((i + 3)%9=4) by omega),if_neg (show ¬ ((i + 3)%9=5) by omega),if_pos (show (i + 3)%9=6 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 6) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ ((i + 6)=4) by omega),if_neg (show ¬ ((i + 6)=5) by omega),if_neg (show ¬ ((i + 6)≤8) by omega),if_neg (show ¬ ((i + 6)=9) by omega),if_pos (show (i + 6)%3=0 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try12 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i+9=n) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : small i := by exact ⟨by omega, by omega⟩
    have p0 : B n (i) = (i + 4) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_neg (show ¬ ((i)%9=3) by omega),if_pos (show (i)%9=4 by omega),ite_true,ite_false] <;> omega
    have p1 : A n (i + 4) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ ((i + 4)=4) by omega),if_neg (show ¬ ((i + 4)=5) by omega),if_neg (show ¬ ((i + 4)≤8) by omega),if_neg (show ¬ ((i + 4)=9) by omega),if_neg (show ¬ ((i + 4)%3=0) by omega),if_neg (show ¬ ((i + 4)%3=1) by omega),ite_true,ite_false] <;> omega
    simp only [if_pos sh,p0,p1] <;> omega
private theorem try13 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i+8=n) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 2) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_neg (show ¬ ((i)%9=3) by omega),if_neg (show ¬ ((i)%9=4) by omega),if_pos (show (i)%9=5 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 2) = (i + 5) := by
      simp only [B,if_neg (show ¬ ((i + 2)=0) by omega),if_neg (show ¬ ((i + 2)=1) by omega),if_neg (show ¬ ((i + 2)=2) by omega),if_neg (show ¬ ((i + 2)=3) by omega),if_neg (show ¬ (n-2≤(i + 2)) by omega),if_neg (show ¬ ((i + 2)%9=0) by omega),if_neg (show ¬ ((i + 2)%9=1) by omega),if_neg (show ¬ ((i + 2)%9=2) by omega),if_neg (show ¬ ((i + 2)%9=3) by omega),if_neg (show ¬ ((i + 2)%9=4) by omega),if_neg (show ¬ ((i + 2)%9=5) by omega),if_neg (show ¬ ((i + 2)%9=6) by omega),if_pos (show (i + 2)%9=7 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 5) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ ((i + 5)=4) by omega),if_neg (show ¬ ((i + 5)=5) by omega),if_neg (show ¬ ((i + 5)≤8) by omega),if_neg (show ¬ ((i + 5)=9) by omega),if_neg (show ¬ ((i + 5)%3=0) by omega),if_pos (show (i + 5)%3=1 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try14 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i+7=n) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 3) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_neg (show ¬ ((i)%9=3) by omega),if_neg (show ¬ ((i)%9=4) by omega),if_neg (show ¬ ((i)%9=5) by omega),if_pos (show (i)%9=6 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 3) = (i + 6) := by
      simp only [B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_pos (show (i + 3)%9=0 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 6) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ ((i + 6)=4) by omega),if_neg (show ¬ ((i + 6)=5) by omega),if_neg (show ¬ ((i + 6)≤8) by omega),if_neg (show ¬ ((i + 6)=9) by omega),if_pos (show (i + 6)%3=0 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try15 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i+6=n) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 3) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_neg (show ¬ ((i)%9=3) by omega),if_neg (show ¬ ((i)%9=4) by omega),if_neg (show ¬ ((i)%9=5) by omega),if_neg (show ¬ ((i)%9=6) by omega),if_pos (show (i)%9=7 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 3) = (i + 4) := by
      simp only [B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_neg (show ¬ ((i + 3)%9=0) by omega),if_pos (show (i + 3)%9=1 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 4) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ ((i + 4)=4) by omega),if_neg (show ¬ ((i + 4)=5) by omega),if_neg (show ¬ ((i + 4)≤8) by omega),if_neg (show ¬ ((i + 4)=9) by omega),if_neg (show ¬ ((i + 4)%3=0) by omega),if_neg (show ¬ ((i + 4)%3=1) by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try16 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i+5=n) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : small i := by exact ⟨by omega, by omega⟩
    have p0 : B n (i) = (i + 5) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_neg (show ¬ ((i)%9=3) by omega),if_neg (show ¬ ((i)%9=4) by omega),if_neg (show ¬ ((i)%9=5) by omega),if_neg (show ¬ ((i)%9=6) by omega),if_neg (show ¬ ((i)%9=7) by omega),ite_true,ite_false] <;> omega
    have p1 : A n (i + 5) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ ((i + 5)=4) by omega),if_neg (show ¬ ((i + 5)=5) by omega),if_neg (show ¬ ((i + 5)≤8) by omega),if_neg (show ¬ ((i + 5)=9) by omega),if_neg (show ¬ ((i + 5)%3=0) by omega),if_pos (show (i + 5)%3=1 by omega),ite_true,ite_false] <;> omega
    simp only [if_pos sh,p0,p1] <;> omega
private theorem try17 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i+4=n) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 3) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_pos (show (i)%9=0 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 3) = (i + 7 - (n)) := by
      simp only [B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_pos (show n-2≤(i + 3) by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 7 - (n)) = (n - (4)) := by
      simp only [A,if_neg (show ¬ ((i + 7 - (n))=0) by omega),if_neg (show ¬ ((i + 7 - (n))=1) by omega),if_neg (show ¬ ((i + 7 - (n))=2) by omega),if_pos (show (i + 7 - (n))=3 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try18 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i+3=n) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 1) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_pos (show (i)%9=1 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 1) = (i + 5 - (n)) := by
      simp only [B,if_neg (show ¬ ((i + 1)=0) by omega),if_neg (show ¬ ((i + 1)=1) by omega),if_neg (show ¬ ((i + 1)=2) by omega),if_neg (show ¬ ((i + 1)=3) by omega),if_pos (show n-2≤(i + 1) by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 5 - (n)) = (n - (3)) := by
      simp only [A,if_neg (show ¬ ((i + 5 - (n))=0) by omega),if_neg (show ¬ ((i + 5 - (n))=1) by omega),if_pos (show (i + 5 - (n))=2 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try19 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i+2=n) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 4 - (n)) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_pos (show n-2≤(i) by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 4 - (n)) = (1) := by
      simp only [B,if_neg (show ¬ ((i + 4 - (n))=0) by omega),if_neg (show ¬ ((i + 4 - (n))=1) by omega),if_pos (show (i + 4 - (n))=2 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (1) = (n - (2)) := by
      simp only [A,if_neg (show ¬ ((1)=0) by omega),if_pos (show (1)=1 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try20 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i+1=n) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 4 - (n)) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_pos (show n-2≤(i) by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 4 - (n)) = (5) := by
      simp only [B,if_neg (show ¬ ((i + 4 - (n))=0) by omega),if_neg (show ¬ ((i + 4 - (n))=1) by omega),if_neg (show ¬ ((i + 4 - (n))=2) by omega),if_pos (show (i + 4 - (n))=3 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (5) = (n - (1)) := by
      simp only [A,if_neg (show ¬ ((5)=0) by omega),if_neg (show ¬ ((5)=1) by omega),if_neg (show ¬ ((5)=2) by omega),if_neg (show ¬ ((5)=3) by omega),if_neg (show ¬ ((5)=4) by omega),if_pos (show (5)=5 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try21 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : i+0=n) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : small i := by exact ⟨by omega, by omega⟩
    have p0 : B n (i) = (i + 4 - (n)) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_pos (show n-2≤(i) by omega),ite_true,ite_false] <;> omega
    have p1 : A n (i + 4 - (n)) = (n) := by
      simp only [A,if_neg (show ¬ ((i + 4 - (n))=0) by omega),if_neg (show ¬ ((i + 4 - (n))=1) by omega),if_neg (show ¬ ((i + 4 - (n))=2) by omega),if_neg (show ¬ ((i + 4 - (n))=3) by omega),if_pos (show (i + 4 - (n))=4 by omega),ite_true,ite_false] <;> omega
    simp only [if_pos sh,p0,p1] <;> omega
private theorem try22 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : 10≤i ∧ i+12≤n ∧ i%9=0) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 3) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_pos (show (i)%9=0 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 3) = (i + 6) := by
      simp only [B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_neg (show ¬ ((i + 3)%9=0) by omega),if_neg (show ¬ ((i + 3)%9=1) by omega),if_neg (show ¬ ((i + 3)%9=2) by omega),if_pos (show (i + 3)%9=3 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 6) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ ((i + 6)=4) by omega),if_neg (show ¬ ((i + 6)=5) by omega),if_neg (show ¬ ((i + 6)≤8) by omega),if_neg (show ¬ ((i + 6)=9) by omega),if_pos (show (i + 6)%3=0 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try23 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : 10≤i ∧ i+12≤n ∧ i%9=1) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 1) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_pos (show (i)%9=1 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 1) = (i + 4) := by
      simp only [B,if_neg (show ¬ ((i + 1)=0) by omega),if_neg (show ¬ ((i + 1)=1) by omega),if_neg (show ¬ ((i + 1)=2) by omega),if_neg (show ¬ ((i + 1)=3) by omega),if_neg (show ¬ (n-2≤(i + 1)) by omega),if_neg (show ¬ ((i + 1)%9=0) by omega),if_neg (show ¬ ((i + 1)%9=1) by omega),if_pos (show (i + 1)%9=2 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 4) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ ((i + 4)=4) by omega),if_neg (show ¬ ((i + 4)=5) by omega),if_neg (show ¬ ((i + 4)≤8) by omega),if_neg (show ¬ ((i + 4)=9) by omega),if_neg (show ¬ ((i + 4)%3=0) by omega),if_neg (show ¬ ((i + 4)%3=1) by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try24 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : 10≤i ∧ i+12≤n ∧ i%9=2) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 3) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_pos (show (i)%9=2 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 3) = (i + 5) := by
      simp only [B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_neg (show ¬ ((i + 3)%9=0) by omega),if_neg (show ¬ ((i + 3)%9=1) by omega),if_neg (show ¬ ((i + 3)%9=2) by omega),if_neg (show ¬ ((i + 3)%9=3) by omega),if_neg (show ¬ ((i + 3)%9=4) by omega),if_pos (show (i + 3)%9=5 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 5) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ ((i + 5)=4) by omega),if_neg (show ¬ ((i + 5)=5) by omega),if_neg (show ¬ ((i + 5)≤8) by omega),if_neg (show ¬ ((i + 5)=9) by omega),if_neg (show ¬ ((i + 5)%3=0) by omega),if_pos (show (i + 5)%3=1 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try25 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : 10≤i ∧ i+12≤n ∧ i%9=3) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 3) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_pos (show (i)%9=3 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 3) = (i + 6) := by
      simp only [B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_neg (show ¬ ((i + 3)%9=0) by omega),if_neg (show ¬ ((i + 3)%9=1) by omega),if_neg (show ¬ ((i + 3)%9=2) by omega),if_neg (show ¬ ((i + 3)%9=3) by omega),if_neg (show ¬ ((i + 3)%9=4) by omega),if_neg (show ¬ ((i + 3)%9=5) by omega),if_pos (show (i + 3)%9=6 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 6) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ ((i + 6)=4) by omega),if_neg (show ¬ ((i + 6)=5) by omega),if_neg (show ¬ ((i + 6)≤8) by omega),if_neg (show ¬ ((i + 6)=9) by omega),if_pos (show (i + 6)%3=0 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try26 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : 10≤i ∧ i+12≤n ∧ i%9=4) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : small i := by exact ⟨by omega, by omega⟩
    have p0 : B n (i) = (i + 4) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_neg (show ¬ ((i)%9=3) by omega),if_pos (show (i)%9=4 by omega),ite_true,ite_false] <;> omega
    have p1 : A n (i + 4) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ ((i + 4)=4) by omega),if_neg (show ¬ ((i + 4)=5) by omega),if_neg (show ¬ ((i + 4)≤8) by omega),if_neg (show ¬ ((i + 4)=9) by omega),if_neg (show ¬ ((i + 4)%3=0) by omega),if_neg (show ¬ ((i + 4)%3=1) by omega),ite_true,ite_false] <;> omega
    simp only [if_pos sh,p0,p1] <;> omega
private theorem try27 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : 10≤i ∧ i+12≤n ∧ i%9=5) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 2) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_neg (show ¬ ((i)%9=3) by omega),if_neg (show ¬ ((i)%9=4) by omega),if_pos (show (i)%9=5 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 2) = (i + 5) := by
      simp only [B,if_neg (show ¬ ((i + 2)=0) by omega),if_neg (show ¬ ((i + 2)=1) by omega),if_neg (show ¬ ((i + 2)=2) by omega),if_neg (show ¬ ((i + 2)=3) by omega),if_neg (show ¬ (n-2≤(i + 2)) by omega),if_neg (show ¬ ((i + 2)%9=0) by omega),if_neg (show ¬ ((i + 2)%9=1) by omega),if_neg (show ¬ ((i + 2)%9=2) by omega),if_neg (show ¬ ((i + 2)%9=3) by omega),if_neg (show ¬ ((i + 2)%9=4) by omega),if_neg (show ¬ ((i + 2)%9=5) by omega),if_neg (show ¬ ((i + 2)%9=6) by omega),if_pos (show (i + 2)%9=7 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 5) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ ((i + 5)=4) by omega),if_neg (show ¬ ((i + 5)=5) by omega),if_neg (show ¬ ((i + 5)≤8) by omega),if_neg (show ¬ ((i + 5)=9) by omega),if_neg (show ¬ ((i + 5)%3=0) by omega),if_pos (show (i + 5)%3=1 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try28 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : 10≤i ∧ i+12≤n ∧ i%9=6) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 3) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_neg (show ¬ ((i)%9=3) by omega),if_neg (show ¬ ((i)%9=4) by omega),if_neg (show ¬ ((i)%9=5) by omega),if_pos (show (i)%9=6 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 3) = (i + 6) := by
      simp only [B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_pos (show (i + 3)%9=0 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 6) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 6)=0) by omega),if_neg (show ¬ ((i + 6)=1) by omega),if_neg (show ¬ ((i + 6)=2) by omega),if_neg (show ¬ ((i + 6)=3) by omega),if_neg (show ¬ ((i + 6)=4) by omega),if_neg (show ¬ ((i + 6)=5) by omega),if_neg (show ¬ ((i + 6)≤8) by omega),if_neg (show ¬ ((i + 6)=9) by omega),if_pos (show (i + 6)%3=0 by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try29 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : 10≤i ∧ i+12≤n ∧ i%9=7) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : ¬ small i := by simp only [small]; omega
    have p0 : B n (i) = (i + 3) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_neg (show ¬ ((i)%9=3) by omega),if_neg (show ¬ ((i)%9=4) by omega),if_neg (show ¬ ((i)%9=5) by omega),if_neg (show ¬ ((i)%9=6) by omega),if_pos (show (i)%9=7 by omega),ite_true,ite_false] <;> omega
    have p1 : B n (i + 3) = (i + 4) := by
      simp only [B,if_neg (show ¬ ((i + 3)=0) by omega),if_neg (show ¬ ((i + 3)=1) by omega),if_neg (show ¬ ((i + 3)=2) by omega),if_neg (show ¬ ((i + 3)=3) by omega),if_neg (show ¬ (n-2≤(i + 3)) by omega),if_neg (show ¬ ((i + 3)%9=0) by omega),if_pos (show (i + 3)%9=1 by omega),ite_true,ite_false] <;> omega
    have p2 : A n (i + 4) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 4)=0) by omega),if_neg (show ¬ ((i + 4)=1) by omega),if_neg (show ¬ ((i + 4)=2) by omega),if_neg (show ¬ ((i + 4)=3) by omega),if_neg (show ¬ ((i + 4)=4) by omega),if_neg (show ¬ ((i + 4)=5) by omega),if_neg (show ¬ ((i + 4)≤8) by omega),if_neg (show ¬ ((i + 4)=9) by omega),if_neg (show ¬ ((i + 4)%3=0) by omega),if_neg (show ¬ ((i + 4)%3=1) by omega),ite_true,ite_false] <;> omega
    simp only [if_neg sh,p0,p1,p2] <;> omega
private theorem try30 (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) (h : 10≤i ∧ i+12≤n ∧ i%9=8) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
    have sh : small i := by exact ⟨by omega, by omega⟩
    have p0 : B n (i) = (i + 5) := by
      simp only [B,if_neg (show ¬ ((i)=0) by omega),if_neg (show ¬ ((i)=1) by omega),if_neg (show ¬ ((i)=2) by omega),if_neg (show ¬ ((i)=3) by omega),if_neg (show ¬ (n-2≤(i)) by omega),if_neg (show ¬ ((i)%9=0) by omega),if_neg (show ¬ ((i)%9=1) by omega),if_neg (show ¬ ((i)%9=2) by omega),if_neg (show ¬ ((i)%9=3) by omega),if_neg (show ¬ ((i)%9=4) by omega),if_neg (show ¬ ((i)%9=5) by omega),if_neg (show ¬ ((i)%9=6) by omega),if_neg (show ¬ ((i)%9=7) by omega),ite_true,ite_false] <;> omega
    have p1 : A n (i + 5) = (i) := by
      simp only [A,if_neg (show ¬ ((i + 5)=0) by omega),if_neg (show ¬ ((i + 5)=1) by omega),if_neg (show ¬ ((i + 5)=2) by omega),if_neg (show ¬ ((i + 5)=3) by omega),if_neg (show ¬ ((i + 5)=4) by omega),if_neg (show ¬ ((i + 5)=5) by omega),if_neg (show ¬ ((i + 5)≤8) by omega),if_neg (show ¬ ((i + 5)=9) by omega),if_neg (show ¬ ((i + 5)%3=0) by omega),if_pos (show (i + 5)%3=1 by omega),ite_true,ite_false] <;> omega
    simp only [if_pos sh,p0,p1] <;> omega
theorem recovers_action (n i : Nat) (hn : 22≤n) (hm : n%9=4) (hi : i≤n) :
    (if small i then A n (B n i) else A n (B n (B n i))) = i := by
  by_cases hsmall : i<10
  · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 by omega) with h|h|h|h|h|h|h|h|h|h
    · exact try0 n i hn hm hi h
    · exact try1 n i hn hm hi h
    · exact try2 n i hn hm hi h
    · exact try3 n i hn hm hi h
    · exact try4 n i hn hm hi h
    · exact try5 n i hn hm hi h
    · exact try6 n i hn hm hi h
    · exact try7 n i hn hm hi h
    · exact try8 n i hn hm hi h
    · exact try9 n i hn hm hi h
  · by_cases hedge : i+12>n
    · rcases (show i+11=n ∨ i+10=n ∨ i+9=n ∨ i+8=n ∨ i+7=n ∨ i+6=n ∨ i+5=n ∨ i+4=n ∨ i+3=n ∨ i+2=n ∨ i+1=n ∨ i+0=n by omega) with h|h|h|h|h|h|h|h|h|h|h|h
      · exact try10 n i hn hm hi h
      · exact try11 n i hn hm hi h
      · exact try12 n i hn hm hi h
      · exact try13 n i hn hm hi h
      · exact try14 n i hn hm hi h
      · exact try15 n i hn hm hi h
      · exact try16 n i hn hm hi h
      · exact try17 n i hn hm hi h
      · exact try18 n i hn hm hi h
      · exact try19 n i hn hm hi h
      · exact try20 n i hn hm hi h
      · exact try21 n i hn hm hi h
    · rcases (show 10≤i ∧ i+12≤n ∧ i%9=0 ∨ 10≤i ∧ i+12≤n ∧ i%9=1 ∨ 10≤i ∧ i+12≤n ∧ i%9=2 ∨ 10≤i ∧ i+12≤n ∧ i%9=3 ∨ 10≤i ∧ i+12≤n ∧ i%9=4 ∨ 10≤i ∧ i+12≤n ∧ i%9=5 ∨ 10≤i ∧ i+12≤n ∧ i%9=6 ∨ 10≤i ∧ i+12≤n ∧ i%9=7 ∨ 10≤i ∧ i+12≤n ∧ i%9=8 by omega) with h|h|h|h|h|h|h|h|h
      · exact try22 n i hn hm hi h
      · exact try23 n i hn hm hi h
      · exact try24 n i hn hm hi h
      · exact try25 n i hn hm hi h
      · exact try26 n i hn hm hi h
      · exact try27 n i hn hm hi h
      · exact try28 n i hn hm hi h
      · exact try29 n i hn hm hi h
      · exact try30 n i hn hm hi h
#print axioms recovers_action
end CycleMap560
