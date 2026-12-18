import Mathlib.Tactic
namespace Twist549
set_option maxHeartbeats 200000
set_option maxRecDepth 15000

def g (n i : ℕ) : ℕ :=
  if i=0 then 0 else if i=1 then 5 else if i=2 then 4
  else if i+3 ≤ n then i+3 else if i+2=n then 2 else if i+1=n then 3 else 1

def ri (n i : ℕ) : ℕ := if i ≤ 1 then i else if i=2 then n else i-1

def original (n i : ℕ) : ℕ :=
  g n (g n (ri n (g n (ri n (g n (ri n i))))))

def twist (n i : ℕ) : ℕ :=
  if i=0 then 0 else if i+9 ≤ n then i+9
  else if i+4=n then 6 else if i+3=n then 5 else i+9-n

def relabel (i : ℕ) : ℕ :=
  if i=1 then 3 else if i=2 then 1 else if i=3 then 2 else i

theorem relabel_injective : Function.Injective relabel := by
  intro i j he
  unfold relabel at he
  split_ifs at he <;> omega

theorem small0 (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : i=0) :
    relabel (original n i) = twist n (relabel i) := by
  subst i
  have e0 : ri n 0 = 0 := by unfold ri; simp only [ite_true,ite_false,ite_eq_left (show 0≤1 by omega)] <;> omega
  have e1 : g n 0 = 0 := by unfold g; simp only [ite_true,ite_false,ite_eq_left (show 0=0 by omega)] <;> omega
  have ha : relabel 0 = 0 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(0=1) by omega),ite_eq_right (show ¬(0=2) by omega),ite_eq_right (show ¬(0=3) by omega)] <;> omega
  have hb : relabel 0 = 0 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(0=1) by omega),ite_eq_right (show ¬(0=2) by omega),ite_eq_right (show ¬(0=3) by omega)] <;> omega
  simp only [Nat.sub_zero,original,e0,e1,ha,hb] <;> (unfold twist; simp only [ite_true,ite_false,ite_eq_left (show 0=0 by omega)] <;> omega)


theorem small1 (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : i=1) :
    relabel (original n i) = twist n (relabel i) := by
  subst i
  have e0 : ri n 1 = 1 := by unfold ri; simp only [ite_true,ite_false,ite_eq_left (show 1≤1 by omega)] <;> omega
  have e1 : g n 1 = 5 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(1=0) by omega),ite_eq_left (show 1=1 by omega)] <;> omega
  have e2 : ri n 5 = 4 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(5≤1) by omega),ite_eq_right (show ¬(5=2) by omega)] <;> omega
  have e3 : g n 4 = 7 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(4=0) by omega),ite_eq_right (show ¬(4=1) by omega),ite_eq_right (show ¬(4=2) by omega),ite_eq_left (show 4+3≤n by omega)] <;> omega
  have e4 : ri n 7 = 6 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(7≤1) by omega),ite_eq_right (show ¬(7=2) by omega)] <;> omega
  have e5 : g n 6 = 9 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(6=0) by omega),ite_eq_right (show ¬(6=1) by omega),ite_eq_right (show ¬(6=2) by omega),ite_eq_left (show 6+3≤n by omega)] <;> omega
  have e6 : g n 9 = 12 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(9=0) by omega),ite_eq_right (show ¬(9=1) by omega),ite_eq_right (show ¬(9=2) by omega),ite_eq_left (show 9+3≤n by omega)] <;> omega
  have ha : relabel 12 = 12 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(12=1) by omega),ite_eq_right (show ¬(12=2) by omega),ite_eq_right (show ¬(12=3) by omega)] <;> omega
  have hb : relabel 1 = 3 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_left (show 1=1 by omega)] <;> omega
  simp only [Nat.sub_zero,original,e0,e1,e2,e3,e4,e5,e6,ha,hb] <;> (unfold twist; simp only [ite_true,ite_false,ite_eq_right (show ¬(3=0) by omega),ite_eq_left (show 3+9≤n by omega)] <;> omega)


theorem small2 (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : i=2) :
    relabel (original n i) = twist n (relabel i) := by
  subst i
  have e0 : ri n 2 = n := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(2≤1) by omega),ite_eq_left (show 2=2 by omega)] <;> omega
  have e1 : g n n = 1 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(n=0) by omega),ite_eq_right (show ¬(n=1) by omega),ite_eq_right (show ¬(n=2) by omega),ite_eq_right (show ¬(n+3≤n) by omega),ite_eq_right (show ¬(n+2=n) by omega),ite_eq_right (show ¬(n+1=n) by omega)] <;> omega
  have e2 : ri n 1 = 1 := by unfold ri; simp only [ite_true,ite_false,ite_eq_left (show 1≤1 by omega)] <;> omega
  have e3 : g n 1 = 5 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(1=0) by omega),ite_eq_left (show 1=1 by omega)] <;> omega
  have e4 : ri n 5 = 4 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(5≤1) by omega),ite_eq_right (show ¬(5=2) by omega)] <;> omega
  have e5 : g n 4 = 7 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(4=0) by omega),ite_eq_right (show ¬(4=1) by omega),ite_eq_right (show ¬(4=2) by omega),ite_eq_left (show 4+3≤n by omega)] <;> omega
  have e6 : g n 7 = 10 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(7=0) by omega),ite_eq_right (show ¬(7=1) by omega),ite_eq_right (show ¬(7=2) by omega),ite_eq_left (show 7+3≤n by omega)] <;> omega
  have ha : relabel 10 = 10 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(10=1) by omega),ite_eq_right (show ¬(10=2) by omega),ite_eq_right (show ¬(10=3) by omega)] <;> omega
  have hb : relabel 2 = 1 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(2=1) by omega),ite_eq_left (show 2=2 by omega)] <;> omega
  simp only [Nat.sub_zero,original,e0,e1,e2,e3,e4,e5,e6,ha,hb] <;> (unfold twist; simp only [ite_true,ite_false,ite_eq_right (show ¬(1=0) by omega),ite_eq_left (show 1+9≤n by omega)] <;> omega)


theorem small3 (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : i=3) :
    relabel (original n i) = twist n (relabel i) := by
  subst i
  have e0 : ri n 3 = 2 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(3≤1) by omega),ite_eq_right (show ¬(3=2) by omega)] <;> omega
  have e1 : g n 2 = 4 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(2=0) by omega),ite_eq_right (show ¬(2=1) by omega),ite_eq_left (show 2=2 by omega)] <;> omega
  have e2 : ri n 4 = 3 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(4≤1) by omega),ite_eq_right (show ¬(4=2) by omega)] <;> omega
  have e3 : g n 3 = 6 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(3=0) by omega),ite_eq_right (show ¬(3=1) by omega),ite_eq_right (show ¬(3=2) by omega),ite_eq_left (show 3+3≤n by omega)] <;> omega
  have e4 : ri n 6 = 5 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(6≤1) by omega),ite_eq_right (show ¬(6=2) by omega)] <;> omega
  have e5 : g n 5 = 8 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(5=0) by omega),ite_eq_right (show ¬(5=1) by omega),ite_eq_right (show ¬(5=2) by omega),ite_eq_left (show 5+3≤n by omega)] <;> omega
  have e6 : g n 8 = 11 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(8=0) by omega),ite_eq_right (show ¬(8=1) by omega),ite_eq_right (show ¬(8=2) by omega),ite_eq_left (show 8+3≤n by omega)] <;> omega
  have ha : relabel 11 = 11 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(11=1) by omega),ite_eq_right (show ¬(11=2) by omega),ite_eq_right (show ¬(11=3) by omega)] <;> omega
  have hb : relabel 3 = 2 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(3=1) by omega),ite_eq_right (show ¬(3=2) by omega),ite_eq_left (show 3=3 by omega)] <;> omega
  simp only [Nat.sub_zero,original,e0,e1,e2,e3,e4,e5,e6,ha,hb] <;> (unfold twist; simp only [ite_true,ite_false,ite_eq_right (show ¬(2=0) by omega),ite_eq_left (show 2+9≤n by omega)] <;> omega)


theorem small4 (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : i=4) :
    relabel (original n i) = twist n (relabel i) := by
  subst i
  have e0 : ri n 4 = 3 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(4≤1) by omega),ite_eq_right (show ¬(4=2) by omega)] <;> omega
  have e1 : g n 3 = 6 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(3=0) by omega),ite_eq_right (show ¬(3=1) by omega),ite_eq_right (show ¬(3=2) by omega),ite_eq_left (show 3+3≤n by omega)] <;> omega
  have e2 : ri n 6 = 5 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(6≤1) by omega),ite_eq_right (show ¬(6=2) by omega)] <;> omega
  have e3 : g n 5 = 8 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(5=0) by omega),ite_eq_right (show ¬(5=1) by omega),ite_eq_right (show ¬(5=2) by omega),ite_eq_left (show 5+3≤n by omega)] <;> omega
  have e4 : ri n 8 = 7 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(8≤1) by omega),ite_eq_right (show ¬(8=2) by omega)] <;> omega
  have e5 : g n 7 = 10 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(7=0) by omega),ite_eq_right (show ¬(7=1) by omega),ite_eq_right (show ¬(7=2) by omega),ite_eq_left (show 7+3≤n by omega)] <;> omega
  have e6 : g n 10 = 13 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(10=0) by omega),ite_eq_right (show ¬(10=1) by omega),ite_eq_right (show ¬(10=2) by omega),ite_eq_left (show 10+3≤n by omega)] <;> omega
  have ha : relabel 13 = 13 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(13=1) by omega),ite_eq_right (show ¬(13=2) by omega),ite_eq_right (show ¬(13=3) by omega)] <;> omega
  have hb : relabel 4 = 4 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(4=1) by omega),ite_eq_right (show ¬(4=2) by omega),ite_eq_right (show ¬(4=3) by omega)] <;> omega
  simp only [Nat.sub_zero,original,e0,e1,e2,e3,e4,e5,e6,ha,hb] <;> (unfold twist; simp only [ite_true,ite_false,ite_eq_right (show ¬(4=0) by omega),ite_eq_left (show 4+9≤n by omega)] <;> omega)


theorem small5 (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : i=5) :
    relabel (original n i) = twist n (relabel i) := by
  subst i
  have e0 : ri n 5 = 4 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(5≤1) by omega),ite_eq_right (show ¬(5=2) by omega)] <;> omega
  have e1 : g n 4 = 7 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(4=0) by omega),ite_eq_right (show ¬(4=1) by omega),ite_eq_right (show ¬(4=2) by omega),ite_eq_left (show 4+3≤n by omega)] <;> omega
  have e2 : ri n 7 = 6 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(7≤1) by omega),ite_eq_right (show ¬(7=2) by omega)] <;> omega
  have e3 : g n 6 = 9 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(6=0) by omega),ite_eq_right (show ¬(6=1) by omega),ite_eq_right (show ¬(6=2) by omega),ite_eq_left (show 6+3≤n by omega)] <;> omega
  have e4 : ri n 9 = 8 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(9≤1) by omega),ite_eq_right (show ¬(9=2) by omega)] <;> omega
  have e5 : g n 8 = 11 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(8=0) by omega),ite_eq_right (show ¬(8=1) by omega),ite_eq_right (show ¬(8=2) by omega),ite_eq_left (show 8+3≤n by omega)] <;> omega
  have e6 : g n 11 = 14 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(11=0) by omega),ite_eq_right (show ¬(11=1) by omega),ite_eq_right (show ¬(11=2) by omega),ite_eq_left (show 11+3≤n by omega)] <;> omega
  have ha : relabel 14 = 14 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(14=1) by omega),ite_eq_right (show ¬(14=2) by omega),ite_eq_right (show ¬(14=3) by omega)] <;> omega
  have hb : relabel 5 = 5 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(5=1) by omega),ite_eq_right (show ¬(5=2) by omega),ite_eq_right (show ¬(5=3) by omega)] <;> omega
  simp only [Nat.sub_zero,original,e0,e1,e2,e3,e4,e5,e6,ha,hb] <;> (unfold twist; simp only [ite_true,ite_false,ite_eq_right (show ¬(5=0) by omega),ite_eq_left (show 5+9≤n by omega)] <;> omega)


theorem small6 (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : i=6) :
    relabel (original n i) = twist n (relabel i) := by
  subst i
  have e0 : ri n 6 = 5 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(6≤1) by omega),ite_eq_right (show ¬(6=2) by omega)] <;> omega
  have e1 : g n 5 = 8 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(5=0) by omega),ite_eq_right (show ¬(5=1) by omega),ite_eq_right (show ¬(5=2) by omega),ite_eq_left (show 5+3≤n by omega)] <;> omega
  have e2 : ri n 8 = 7 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(8≤1) by omega),ite_eq_right (show ¬(8=2) by omega)] <;> omega
  have e3 : g n 7 = 10 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(7=0) by omega),ite_eq_right (show ¬(7=1) by omega),ite_eq_right (show ¬(7=2) by omega),ite_eq_left (show 7+3≤n by omega)] <;> omega
  have e4 : ri n 10 = 9 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(10≤1) by omega),ite_eq_right (show ¬(10=2) by omega)] <;> omega
  have e5 : g n 9 = 12 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(9=0) by omega),ite_eq_right (show ¬(9=1) by omega),ite_eq_right (show ¬(9=2) by omega),ite_eq_left (show 9+3≤n by omega)] <;> omega
  have e6 : g n 12 = 15 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(12=0) by omega),ite_eq_right (show ¬(12=1) by omega),ite_eq_right (show ¬(12=2) by omega),ite_eq_left (show 12+3≤n by omega)] <;> omega
  have ha : relabel 15 = 15 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(15=1) by omega),ite_eq_right (show ¬(15=2) by omega),ite_eq_right (show ¬(15=3) by omega)] <;> omega
  have hb : relabel 6 = 6 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(6=1) by omega),ite_eq_right (show ¬(6=2) by omega),ite_eq_right (show ¬(6=3) by omega)] <;> omega
  simp only [Nat.sub_zero,original,e0,e1,e2,e3,e4,e5,e6,ha,hb] <;> (unfold twist; simp only [ite_true,ite_false,ite_eq_right (show ¬(6=0) by omega),ite_eq_left (show 6+9≤n by omega)] <;> omega)


theorem middle (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : 6 < i ∧ i+9≤n) :
    relabel (original n i) = twist n (relabel i) := by
  have e0 : ri n i = i-1 := by unfold ri; split_ifs <;> omega
  have e1 : g n (i-1) = i+2 := by unfold g; split_ifs <;> omega
  have e2 : ri n (i+2) = i+1 := by unfold ri; split_ifs <;> omega
  have e3 : g n (i+1) = i+4 := by unfold g; split_ifs <;> omega
  have e4 : ri n (i+4) = i+3 := by unfold ri; split_ifs <;> omega
  have e5 : g n (i+3) = i+6 := by unfold g; split_ifs <;> omega
  have e6 : g n (i+6) = i+9 := by unfold g; split_ifs <;> omega
  simp only [Nat.sub_zero,original,e0,e1,e2,e3,e4,e5,e6]
  rw [show relabel (i+9)=i+9 by unfold relabel; split_ifs <;> omega,
      show relabel i=i by unfold relabel; split_ifs <;> omega]
  unfold twist
  split_ifs <;> omega


theorem end0 (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : n-i=0) (hlarge : 6 < i) :
    relabel (original n i) = twist n (relabel i) := by
  rw [show i=n-0 by omega]
  have e0 : ri n n = (n-1) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(n≤1) by omega),ite_eq_right (show ¬(n=2) by omega)] <;> omega
  have e1 : g n (n-1) = 3 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-1)=0) by omega),ite_eq_right (show ¬((n-1)=1) by omega),ite_eq_right (show ¬((n-1)=2) by omega),ite_eq_right (show ¬((n-1)+3≤n) by omega),ite_eq_right (show ¬((n-1)+2=n) by omega),ite_eq_left (show (n-1)+1=n by omega)] <;> omega
  have e2 : ri n 3 = 2 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(3≤1) by omega),ite_eq_right (show ¬(3=2) by omega)] <;> omega
  have e3 : g n 2 = 4 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(2=0) by omega),ite_eq_right (show ¬(2=1) by omega),ite_eq_left (show 2=2 by omega)] <;> omega
  have e4 : ri n 4 = 3 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(4≤1) by omega),ite_eq_right (show ¬(4=2) by omega)] <;> omega
  have e5 : g n 3 = 6 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(3=0) by omega),ite_eq_right (show ¬(3=1) by omega),ite_eq_right (show ¬(3=2) by omega),ite_eq_left (show 3+3≤n by omega)] <;> omega
  have e6 : g n 6 = 9 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(6=0) by omega),ite_eq_right (show ¬(6=1) by omega),ite_eq_right (show ¬(6=2) by omega),ite_eq_left (show 6+3≤n by omega)] <;> omega
  have ha : relabel 9 = 9 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(9=1) by omega),ite_eq_right (show ¬(9=2) by omega),ite_eq_right (show ¬(9=3) by omega)] <;> omega
  have hb : relabel n = n := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(n=1) by omega),ite_eq_right (show ¬(n=2) by omega),ite_eq_right (show ¬(n=3) by omega)] <;> omega
  simp only [Nat.sub_zero,original,e0,e1,e2,e3,e4,e5,e6,ha,hb] <;> (unfold twist; simp only [ite_true,ite_false,ite_eq_right (show ¬(n=0) by omega),ite_eq_right (show ¬(n+9≤n) by omega),ite_eq_right (show ¬(n+4=n) by omega),ite_eq_right (show ¬(n+3=n) by omega)] <;> omega)


theorem end1 (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : n-i=1) (hlarge : 6 < i) :
    relabel (original n i) = twist n (relabel i) := by
  rw [show i=n-1 by omega]
  have e0 : ri n (n-1) = (n-2) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-1)≤1) by omega),ite_eq_right (show ¬((n-1)=2) by omega)] <;> omega
  have e1 : g n (n-2) = 2 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-2)=0) by omega),ite_eq_right (show ¬((n-2)=1) by omega),ite_eq_right (show ¬((n-2)=2) by omega),ite_eq_right (show ¬((n-2)+3≤n) by omega),ite_eq_left (show (n-2)+2=n by omega)] <;> omega
  have e2 : ri n 2 = n := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(2≤1) by omega),ite_eq_left (show 2=2 by omega)] <;> omega
  have e3 : g n n = 1 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(n=0) by omega),ite_eq_right (show ¬(n=1) by omega),ite_eq_right (show ¬(n=2) by omega),ite_eq_right (show ¬(n+3≤n) by omega),ite_eq_right (show ¬(n+2=n) by omega),ite_eq_right (show ¬(n+1=n) by omega)] <;> omega
  have e4 : ri n 1 = 1 := by unfold ri; simp only [ite_true,ite_false,ite_eq_left (show 1≤1 by omega)] <;> omega
  have e5 : g n 1 = 5 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(1=0) by omega),ite_eq_left (show 1=1 by omega)] <;> omega
  have e6 : g n 5 = 8 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(5=0) by omega),ite_eq_right (show ¬(5=1) by omega),ite_eq_right (show ¬(5=2) by omega),ite_eq_left (show 5+3≤n by omega)] <;> omega
  have ha : relabel 8 = 8 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(8=1) by omega),ite_eq_right (show ¬(8=2) by omega),ite_eq_right (show ¬(8=3) by omega)] <;> omega
  have hb : relabel (n-1) = (n-1) := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-1)=1) by omega),ite_eq_right (show ¬((n-1)=2) by omega),ite_eq_right (show ¬((n-1)=3) by omega)] <;> omega
  simp only [Nat.sub_zero,original,e0,e1,e2,e3,e4,e5,e6,ha,hb] <;> (unfold twist; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-1)=0) by omega),ite_eq_right (show ¬((n-1)+9≤n) by omega),ite_eq_right (show ¬((n-1)+4=n) by omega),ite_eq_right (show ¬((n-1)+3=n) by omega)] <;> omega)


theorem end2 (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : n-i=2) (hlarge : 6 < i) :
    relabel (original n i) = twist n (relabel i) := by
  rw [show i=n-2 by omega]
  have e0 : ri n (n-2) = (n-3) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-2)≤1) by omega),ite_eq_right (show ¬((n-2)=2) by omega)] <;> omega
  have e1 : g n (n-3) = n := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-3)=0) by omega),ite_eq_right (show ¬((n-3)=1) by omega),ite_eq_right (show ¬((n-3)=2) by omega),ite_eq_left (show (n-3)+3≤n by omega)] <;> omega
  have e2 : ri n n = (n-1) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(n≤1) by omega),ite_eq_right (show ¬(n=2) by omega)] <;> omega
  have e3 : g n (n-1) = 3 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-1)=0) by omega),ite_eq_right (show ¬((n-1)=1) by omega),ite_eq_right (show ¬((n-1)=2) by omega),ite_eq_right (show ¬((n-1)+3≤n) by omega),ite_eq_right (show ¬((n-1)+2=n) by omega),ite_eq_left (show (n-1)+1=n by omega)] <;> omega
  have e4 : ri n 3 = 2 := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(3≤1) by omega),ite_eq_right (show ¬(3=2) by omega)] <;> omega
  have e5 : g n 2 = 4 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(2=0) by omega),ite_eq_right (show ¬(2=1) by omega),ite_eq_left (show 2=2 by omega)] <;> omega
  have e6 : g n 4 = 7 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(4=0) by omega),ite_eq_right (show ¬(4=1) by omega),ite_eq_right (show ¬(4=2) by omega),ite_eq_left (show 4+3≤n by omega)] <;> omega
  have ha : relabel 7 = 7 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(7=1) by omega),ite_eq_right (show ¬(7=2) by omega),ite_eq_right (show ¬(7=3) by omega)] <;> omega
  have hb : relabel (n-2) = (n-2) := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-2)=1) by omega),ite_eq_right (show ¬((n-2)=2) by omega),ite_eq_right (show ¬((n-2)=3) by omega)] <;> omega
  simp only [Nat.sub_zero,original,e0,e1,e2,e3,e4,e5,e6,ha,hb] <;> (unfold twist; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-2)=0) by omega),ite_eq_right (show ¬((n-2)+9≤n) by omega),ite_eq_right (show ¬((n-2)+4=n) by omega),ite_eq_right (show ¬((n-2)+3=n) by omega)] <;> omega)


theorem end3 (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : n-i=3) (hlarge : 6 < i) :
    relabel (original n i) = twist n (relabel i) := by
  rw [show i=n-3 by omega]
  have e0 : ri n (n-3) = (n-4) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-3)≤1) by omega),ite_eq_right (show ¬((n-3)=2) by omega)] <;> omega
  have e1 : g n (n-4) = (n-1) := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-4)=0) by omega),ite_eq_right (show ¬((n-4)=1) by omega),ite_eq_right (show ¬((n-4)=2) by omega),ite_eq_left (show (n-4)+3≤n by omega)] <;> omega
  have e2 : ri n (n-1) = (n-2) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-1)≤1) by omega),ite_eq_right (show ¬((n-1)=2) by omega)] <;> omega
  have e3 : g n (n-2) = 2 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-2)=0) by omega),ite_eq_right (show ¬((n-2)=1) by omega),ite_eq_right (show ¬((n-2)=2) by omega),ite_eq_right (show ¬((n-2)+3≤n) by omega),ite_eq_left (show (n-2)+2=n by omega)] <;> omega
  have e4 : ri n 2 = n := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(2≤1) by omega),ite_eq_left (show 2=2 by omega)] <;> omega
  have e5 : g n n = 1 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(n=0) by omega),ite_eq_right (show ¬(n=1) by omega),ite_eq_right (show ¬(n=2) by omega),ite_eq_right (show ¬(n+3≤n) by omega),ite_eq_right (show ¬(n+2=n) by omega),ite_eq_right (show ¬(n+1=n) by omega)] <;> omega
  have e6 : g n 1 = 5 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(1=0) by omega),ite_eq_left (show 1=1 by omega)] <;> omega
  have ha : relabel 5 = 5 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(5=1) by omega),ite_eq_right (show ¬(5=2) by omega),ite_eq_right (show ¬(5=3) by omega)] <;> omega
  have hb : relabel (n-3) = (n-3) := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-3)=1) by omega),ite_eq_right (show ¬((n-3)=2) by omega),ite_eq_right (show ¬((n-3)=3) by omega)] <;> omega
  simp only [Nat.sub_zero,original,e0,e1,e2,e3,e4,e5,e6,ha,hb] <;> (unfold twist; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-3)=0) by omega),ite_eq_right (show ¬((n-3)+9≤n) by omega),ite_eq_right (show ¬((n-3)+4=n) by omega),ite_eq_left (show (n-3)+3=n by omega)] <;> omega)


theorem end4 (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : n-i=4) (hlarge : 6 < i) :
    relabel (original n i) = twist n (relabel i) := by
  rw [show i=n-4 by omega]
  have e0 : ri n (n-4) = (n-5) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-4)≤1) by omega),ite_eq_right (show ¬((n-4)=2) by omega)] <;> omega
  have e1 : g n (n-5) = (n-2) := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-5)=0) by omega),ite_eq_right (show ¬((n-5)=1) by omega),ite_eq_right (show ¬((n-5)=2) by omega),ite_eq_left (show (n-5)+3≤n by omega)] <;> omega
  have e2 : ri n (n-2) = (n-3) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-2)≤1) by omega),ite_eq_right (show ¬((n-2)=2) by omega)] <;> omega
  have e3 : g n (n-3) = n := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-3)=0) by omega),ite_eq_right (show ¬((n-3)=1) by omega),ite_eq_right (show ¬((n-3)=2) by omega),ite_eq_left (show (n-3)+3≤n by omega)] <;> omega
  have e4 : ri n n = (n-1) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬(n≤1) by omega),ite_eq_right (show ¬(n=2) by omega)] <;> omega
  have e5 : g n (n-1) = 3 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-1)=0) by omega),ite_eq_right (show ¬((n-1)=1) by omega),ite_eq_right (show ¬((n-1)=2) by omega),ite_eq_right (show ¬((n-1)+3≤n) by omega),ite_eq_right (show ¬((n-1)+2=n) by omega),ite_eq_left (show (n-1)+1=n by omega)] <;> omega
  have e6 : g n 3 = 6 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(3=0) by omega),ite_eq_right (show ¬(3=1) by omega),ite_eq_right (show ¬(3=2) by omega),ite_eq_left (show 3+3≤n by omega)] <;> omega
  have ha : relabel 6 = 6 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(6=1) by omega),ite_eq_right (show ¬(6=2) by omega),ite_eq_right (show ¬(6=3) by omega)] <;> omega
  have hb : relabel (n-4) = (n-4) := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-4)=1) by omega),ite_eq_right (show ¬((n-4)=2) by omega),ite_eq_right (show ¬((n-4)=3) by omega)] <;> omega
  simp only [Nat.sub_zero,original,e0,e1,e2,e3,e4,e5,e6,ha,hb] <;> (unfold twist; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-4)=0) by omega),ite_eq_right (show ¬((n-4)+9≤n) by omega),ite_eq_left (show (n-4)+4=n by omega)] <;> omega)


theorem end5 (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : n-i=5) (hlarge : 6 < i) :
    relabel (original n i) = twist n (relabel i) := by
  rw [show i=n-5 by omega]
  have e0 : ri n (n-5) = (n-6) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-5)≤1) by omega),ite_eq_right (show ¬((n-5)=2) by omega)] <;> omega
  have e1 : g n (n-6) = (n-3) := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-6)=0) by omega),ite_eq_right (show ¬((n-6)=1) by omega),ite_eq_right (show ¬((n-6)=2) by omega),ite_eq_left (show (n-6)+3≤n by omega)] <;> omega
  have e2 : ri n (n-3) = (n-4) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-3)≤1) by omega),ite_eq_right (show ¬((n-3)=2) by omega)] <;> omega
  have e3 : g n (n-4) = (n-1) := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-4)=0) by omega),ite_eq_right (show ¬((n-4)=1) by omega),ite_eq_right (show ¬((n-4)=2) by omega),ite_eq_left (show (n-4)+3≤n by omega)] <;> omega
  have e4 : ri n (n-1) = (n-2) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-1)≤1) by omega),ite_eq_right (show ¬((n-1)=2) by omega)] <;> omega
  have e5 : g n (n-2) = 2 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-2)=0) by omega),ite_eq_right (show ¬((n-2)=1) by omega),ite_eq_right (show ¬((n-2)=2) by omega),ite_eq_right (show ¬((n-2)+3≤n) by omega),ite_eq_left (show (n-2)+2=n by omega)] <;> omega
  have e6 : g n 2 = 4 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(2=0) by omega),ite_eq_right (show ¬(2=1) by omega),ite_eq_left (show 2=2 by omega)] <;> omega
  have ha : relabel 4 = 4 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(4=1) by omega),ite_eq_right (show ¬(4=2) by omega),ite_eq_right (show ¬(4=3) by omega)] <;> omega
  have hb : relabel (n-5) = (n-5) := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-5)=1) by omega),ite_eq_right (show ¬((n-5)=2) by omega),ite_eq_right (show ¬((n-5)=3) by omega)] <;> omega
  simp only [Nat.sub_zero,original,e0,e1,e2,e3,e4,e5,e6,ha,hb] <;> (unfold twist; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-5)=0) by omega),ite_eq_right (show ¬((n-5)+9≤n) by omega),ite_eq_right (show ¬((n-5)+4=n) by omega),ite_eq_right (show ¬((n-5)+3=n) by omega)] <;> omega)


theorem end6 (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : n-i=6) (hlarge : 6 < i) :
    relabel (original n i) = twist n (relabel i) := by
  rw [show i=n-6 by omega]
  have e0 : ri n (n-6) = (n-7) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-6)≤1) by omega),ite_eq_right (show ¬((n-6)=2) by omega)] <;> omega
  have e1 : g n (n-7) = (n-4) := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-7)=0) by omega),ite_eq_right (show ¬((n-7)=1) by omega),ite_eq_right (show ¬((n-7)=2) by omega),ite_eq_left (show (n-7)+3≤n by omega)] <;> omega
  have e2 : ri n (n-4) = (n-5) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-4)≤1) by omega),ite_eq_right (show ¬((n-4)=2) by omega)] <;> omega
  have e3 : g n (n-5) = (n-2) := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-5)=0) by omega),ite_eq_right (show ¬((n-5)=1) by omega),ite_eq_right (show ¬((n-5)=2) by omega),ite_eq_left (show (n-5)+3≤n by omega)] <;> omega
  have e4 : ri n (n-2) = (n-3) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-2)≤1) by omega),ite_eq_right (show ¬((n-2)=2) by omega)] <;> omega
  have e5 : g n (n-3) = n := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-3)=0) by omega),ite_eq_right (show ¬((n-3)=1) by omega),ite_eq_right (show ¬((n-3)=2) by omega),ite_eq_left (show (n-3)+3≤n by omega)] <;> omega
  have e6 : g n n = 1 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬(n=0) by omega),ite_eq_right (show ¬(n=1) by omega),ite_eq_right (show ¬(n=2) by omega),ite_eq_right (show ¬(n+3≤n) by omega),ite_eq_right (show ¬(n+2=n) by omega),ite_eq_right (show ¬(n+1=n) by omega)] <;> omega
  have ha : relabel 1 = 3 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_left (show 1=1 by omega)] <;> omega
  have hb : relabel (n-6) = (n-6) := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-6)=1) by omega),ite_eq_right (show ¬((n-6)=2) by omega),ite_eq_right (show ¬((n-6)=3) by omega)] <;> omega
  simp only [Nat.sub_zero,original,e0,e1,e2,e3,e4,e5,e6,ha,hb] <;> (unfold twist; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-6)=0) by omega),ite_eq_right (show ¬((n-6)+9≤n) by omega),ite_eq_right (show ¬((n-6)+4=n) by omega),ite_eq_right (show ¬((n-6)+3=n) by omega)] <;> omega)


theorem end7 (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : n-i=7) (hlarge : 6 < i) :
    relabel (original n i) = twist n (relabel i) := by
  rw [show i=n-7 by omega]
  have e0 : ri n (n-7) = (n-8) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-7)≤1) by omega),ite_eq_right (show ¬((n-7)=2) by omega)] <;> omega
  have e1 : g n (n-8) = (n-5) := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-8)=0) by omega),ite_eq_right (show ¬((n-8)=1) by omega),ite_eq_right (show ¬((n-8)=2) by omega),ite_eq_left (show (n-8)+3≤n by omega)] <;> omega
  have e2 : ri n (n-5) = (n-6) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-5)≤1) by omega),ite_eq_right (show ¬((n-5)=2) by omega)] <;> omega
  have e3 : g n (n-6) = (n-3) := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-6)=0) by omega),ite_eq_right (show ¬((n-6)=1) by omega),ite_eq_right (show ¬((n-6)=2) by omega),ite_eq_left (show (n-6)+3≤n by omega)] <;> omega
  have e4 : ri n (n-3) = (n-4) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-3)≤1) by omega),ite_eq_right (show ¬((n-3)=2) by omega)] <;> omega
  have e5 : g n (n-4) = (n-1) := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-4)=0) by omega),ite_eq_right (show ¬((n-4)=1) by omega),ite_eq_right (show ¬((n-4)=2) by omega),ite_eq_left (show (n-4)+3≤n by omega)] <;> omega
  have e6 : g n (n-1) = 3 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-1)=0) by omega),ite_eq_right (show ¬((n-1)=1) by omega),ite_eq_right (show ¬((n-1)=2) by omega),ite_eq_right (show ¬((n-1)+3≤n) by omega),ite_eq_right (show ¬((n-1)+2=n) by omega),ite_eq_left (show (n-1)+1=n by omega)] <;> omega
  have ha : relabel 3 = 2 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(3=1) by omega),ite_eq_right (show ¬(3=2) by omega),ite_eq_left (show 3=3 by omega)] <;> omega
  have hb : relabel (n-7) = (n-7) := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-7)=1) by omega),ite_eq_right (show ¬((n-7)=2) by omega),ite_eq_right (show ¬((n-7)=3) by omega)] <;> omega
  simp only [Nat.sub_zero,original,e0,e1,e2,e3,e4,e5,e6,ha,hb] <;> (unfold twist; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-7)=0) by omega),ite_eq_right (show ¬((n-7)+9≤n) by omega),ite_eq_right (show ¬((n-7)+4=n) by omega),ite_eq_right (show ¬((n-7)+3=n) by omega)] <;> omega)


theorem end8 (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) (h : n-i=8) (hlarge : 6 < i) :
    relabel (original n i) = twist n (relabel i) := by
  rw [show i=n-8 by omega]
  have e0 : ri n (n-8) = (n-9) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-8)≤1) by omega),ite_eq_right (show ¬((n-8)=2) by omega)] <;> omega
  have e1 : g n (n-9) = (n-6) := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-9)=0) by omega),ite_eq_right (show ¬((n-9)=1) by omega),ite_eq_right (show ¬((n-9)=2) by omega),ite_eq_left (show (n-9)+3≤n by omega)] <;> omega
  have e2 : ri n (n-6) = (n-7) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-6)≤1) by omega),ite_eq_right (show ¬((n-6)=2) by omega)] <;> omega
  have e3 : g n (n-7) = (n-4) := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-7)=0) by omega),ite_eq_right (show ¬((n-7)=1) by omega),ite_eq_right (show ¬((n-7)=2) by omega),ite_eq_left (show (n-7)+3≤n by omega)] <;> omega
  have e4 : ri n (n-4) = (n-5) := by unfold ri; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-4)≤1) by omega),ite_eq_right (show ¬((n-4)=2) by omega)] <;> omega
  have e5 : g n (n-5) = (n-2) := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-5)=0) by omega),ite_eq_right (show ¬((n-5)=1) by omega),ite_eq_right (show ¬((n-5)=2) by omega),ite_eq_left (show (n-5)+3≤n by omega)] <;> omega
  have e6 : g n (n-2) = 2 := by unfold g; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-2)=0) by omega),ite_eq_right (show ¬((n-2)=1) by omega),ite_eq_right (show ¬((n-2)=2) by omega),ite_eq_right (show ¬((n-2)+3≤n) by omega),ite_eq_left (show (n-2)+2=n by omega)] <;> omega
  have ha : relabel 2 = 1 := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬(2=1) by omega),ite_eq_left (show 2=2 by omega)] <;> omega
  have hb : relabel (n-8) = (n-8) := by unfold relabel; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-8)=1) by omega),ite_eq_right (show ¬((n-8)=2) by omega),ite_eq_right (show ¬((n-8)=3) by omega)] <;> omega
  simp only [Nat.sub_zero,original,e0,e1,e2,e3,e4,e5,e6,ha,hb] <;> (unfold twist; simp only [ite_true,ite_false,ite_eq_right (show ¬((n-8)=0) by omega),ite_eq_right (show ¬((n-8)+9≤n) by omega),ite_eq_right (show ¬((n-8)+4=n) by omega),ite_eq_right (show ¬((n-8)+3=n) by omega)] <;> omega)



theorem coordinate (n i : ℕ) (hn : 18 ≤ n) (hi : i ≤ n) :
    relabel (original n i) = twist n (relabel i) := by
  rcases (show i ≤ 6 ∨ (6 < i ∧ i + 9 ≤ n) ∨ (6 < i ∧ n < i + 9) from by omega) with h | h | h
  · interval_cases i
    · exact small0 n 0 hn (by omega) rfl
    · exact small1 n 1 hn (by omega) rfl
    · exact small2 n 2 hn (by omega) rfl
    · exact small3 n 3 hn (by omega) rfl
    · exact small4 n 4 hn (by omega) rfl
    · exact small5 n 5 hn (by omega) rfl
    · exact small6 n 6 hn (by omega) rfl
  · exact middle n i hn hi h
  · have hd : n-i≤8 := by omega
    interval_cases hk : n-i
    · exact end0 n i hn hi hk h.1
    · exact end1 n i hn hi hk h.1
    · exact end2 n i hn hi hk h.1
    · exact end3 n i hn hi hk h.1
    · exact end4 n i hn hi hk h.1
    · exact end5 n i hn hi hk h.1
    · exact end6 n i hn hi hk h.1
    · exact end7 n i hn hi hk h.1
    · exact end8 n i hn hi hk h.1

def proj (i : ℕ) : ℕ :=
  if i%3=0 then i-1 else i

theorem fold (n i : ℕ) (hn : 12 ≤ n) (hd : n%3=0) (hi : 1 ≤ i) (hni : i ≤ n) :
    proj (twist n i) - 1 = (proj i - 1 + 9)%n := by
  have hp : 1 ≤ proj i := by unfold proj; split_ifs <;> omega
  have hp' : proj i ≤ i := by unfold proj; split_ifs <;> omega
  unfold twist
  split_ifs with h0 h1 h2 h3
  · omega
  · have e : (proj i-1+9)%n=proj i-1+9 := by apply Nat.mod_eq_of_lt; omega
    rw [e]
    unfold proj
    split_ifs <;> omega
  · have hj : i%3=2 := by omega
    norm_num [proj, hj]
    rw [Nat.mod_eq_sub_mod (show n≤ i-1+9 by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have hj : i%3=0 := by omega
    norm_num [proj,hj]
    rw [Nat.mod_eq_sub_mod (by omega : n≤ i-1-1+9),Nat.mod_eq_of_lt (by omega)]
    omega
  · have hside : (proj i-1+9)<n ∨ n ≤ proj i-1+9 := by omega
    rcases hside with hx|hx
    · have hm : i+9=n+1 ∧ i%3=0 := by unfold proj at hx; split_ifs at hx <;> omega
      norm_num [show i+9-n = 1 by omega,proj,hm.2,Nat.mod_eq_of_lt hx]
      omega
    · rw [Nat.mod_eq_sub_mod hx,Nat.mod_eq_of_lt (by omega)]
      unfold proj
      split_ifs <;> omega

theorem proj_fiber {x y z : ℕ} (hy : y≠x) (hz : z≠x)
    (hxy : proj x=proj y) (hxz : proj x=proj z) : y=z := by
  unfold proj at hxy hxz
  split_ifs at hxy hxz <;> omega
def run (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | k+1, i => f (run f k i)

theorem run_add (f : ℕ→ℕ) (a b i : ℕ) :
    run f (a+b) i = run f b (run f a i) := by
  induction b with
  | zero => simp [run]
  | succ b ih => simp [Nat.add_succ,run,ih]

theorem twist_range {n i : ℕ} (hn : 12 ≤ n) (h : 1 ≤ i ∧ i ≤ n) :
    1 ≤ twist n i ∧ twist n i ≤ n := by
  unfold twist
  split_ifs <;> omega

theorem twist_inj {n i j : ℕ} (hn : 12 ≤ n) (hi : i ≤ n) (hj : j ≤ n)
    (h : twist n i=twist n j) : i=j := by
  unfold twist at h
  split_ifs at h <;> omega

theorem run_range {n i : ℕ} (hn : 12 ≤ n) (hi : 1 ≤ i ∧ i ≤ n) (k : ℕ) :
    1 ≤ run (twist n) k i ∧ run (twist n) k i ≤ n := by
  induction k with
  | zero => exact hi
  | succ k ih => exact twist_range hn ih

theorem run_inj {n i j : ℕ} (hn : 12 ≤ n) (hi : 1 ≤ i ∧ i ≤ n) (hj : 1 ≤ j ∧ j ≤ n)
    (k : ℕ) (h : run (twist n) k i=run (twist n) k j) : i=j := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact ih (twist_inj hn (run_range hn hi k).2 (run_range hn hj k).2 h)

theorem run_fold {n i : ℕ} (hn : 12 ≤ n) (hd : n%3=0) (hi : 1 ≤ i ∧ i ≤ n) (k : ℕ) :
    proj (run (twist n) k i) - 1 = (proj i-1+9*k)%n := by
  induction k with
  | zero =>
    have hp : proj i ≤ n := by unfold proj; split_ifs <;> omega
    simp [run,Nat.mod_eq_of_lt (show proj i-1<n by omega)]
  | succ k ih =>
    have h := run_range hn hi k
    change proj (twist n (run (twist n) k i))-1 = _
    rw [fold n _ hn hd h.1 h.2, ih, Nat.mod_add_mod, Nat.mul_succ, Nat.add_assoc]

theorem twist_period (m i : ℕ) (hm : 4 ≤ m) (hi : i ≤ 3*m) :
    run (twist (3*m)) (2*m) i=i := by
  let n := 3*m
  have hn : 12 ≤ n := by dsimp [n]; omega
  by_cases h0 : i=0
  · subst i
    have H (k : ℕ) : run (twist n) k 0=0 := by
      induction k with
      | zero => rfl
      | succ k ih => simp [run,ih,twist]
    exact H _
  have lift (j : ℕ) (hj : 1 ≤ j ∧ j ≤ n) :
      proj (run (twist n) m j) = proj j := by
    have h := run_fold hn (by simp [n]) hj m
    rw [show 9*m=n*3 by dsimp [n]; omega,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show proj j-1<n by unfold proj; split_ifs <;> omega)] at h
    have hv := (run_range hn hj m).1
    have hp : 1 ≤ proj j := by unfold proj; split_ifs <;> omega
    have hq : 1 ≤ proj (run (twist n) m j) := by unfold proj; split_ifs <;> omega
    omega
  have hp : 1 ≤ i ∧ i ≤ n := by dsimp [n]; omega
  let j := run (twist n) m i
  have hj : 1 ≤ j ∧ j ≤ n := run_range hn hp m
  have he : proj i = proj j := (lift i hp).symm
  have he' : proj i = proj (run (twist n) m j) := he.trans (lift j hj).symm
  change run (twist n) (2*m) i=i
  rw [show 2*m=m+m by omega,run_add]
  by_cases hji : j=i
  · change run (twist n) m j=i
    rwa [hji]
  by_contra hbad
  have e := proj_fiber hji hbad he he'
  exact hji (run_inj hn hj hp m e.symm)

#print axioms coordinate
#print axioms fold
#print axioms twist_period
end Twist549
