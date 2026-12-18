import Chart511
open Function
namespace Weighted511
open Chart511
theorem edge6_0 (k : Nat) : (Eidx (3*(6*k+6)))^[(3*k+2)] 0 = (3*(6*k+6)-5) := by
  have he : Eidx (3*(6*k+6)) 0 = 7 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_one (D:=3*(6*k+6)) (x:=7) (k:=(3*k+0)) (by decide) (by decide) (by omega) (by omega)
  rw [show (3*k+2) = ((3*k+0)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge6_1 (k : Nat) : (Eidx (3*(6*k+6)))^[(4*k+3)] 1 = (3*(6*k+6)-4) := by
  have he : Eidx (3*(6*k+6)) 1 = 5 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+6)) (x:=5) (k:=(2*k+0)) (by decide) (by decide) (by omega) (by omega)
  have hc : (5+9*(2*k+0)+jump (5+9*(2*k+0)) < 3*(6*k+6)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_true] at hh
  rw [show (4*k+3) = (2*(2*k+0)+2)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge6_2 (k : Nat) : (Eidx (3*(6*k+6)))^[(4*k+3)] 2 = (3*(6*k+6)-3) := by
  have he : Eidx (3*(6*k+6)) 2 = 6 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+6)) (x:=6) (k:=(2*k+0)) (by decide) (by decide) (by omega) (by omega)
  have hc : (6+9*(2*k+0)+jump (6+9*(2*k+0)) < 3*(6*k+6)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_true] at hh
  rw [show (4*k+3) = (2*(2*k+0)+2)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge6_3 (k : Nat) : (Eidx (3*(6*k+6)))^[1] (3*(6*k+6)-6) = (3*(6*k+6)-0) := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge6_4 (k : Nat) : (Eidx (3*(6*k+6)))^[1] (3*(6*k+6)-5) = 1 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge6_5 (k : Nat) : (Eidx (3*(6*k+6)))^[1] (3*(6*k+6)-4) = (3*(6*k+6)-1) := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge6_6 (k : Nat) : (Eidx (3*(6*k+6)))^[1] (3*(6*k+6)-3) = 0 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge6_7 (k : Nat) : (Eidx (3*(6*k+6)))^[(4*k+3)] (3*(6*k+6)-2) = (3*(6*k+6)-6) := by
  have he : Eidx (3*(6*k+6)) (3*(6*k+6)-2) = 3 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+6)) (x:=3) (k:=(2*k+0)) (by decide) (by decide) (by omega) (by omega)
  have hc : (3+9*(2*k+0)+jump (3+9*(2*k+0)) < 3*(6*k+6)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_true] at hh
  rw [show (4*k+3) = (2*(2*k+0)+2)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge6_8 (k : Nat) : (Eidx (3*(6*k+6)))^[(3*k+3)] (3*(6*k+6)-1) = (3*(6*k+6)-2) := by
  have he : Eidx (3*(6*k+6)) (3*(6*k+6)-1) = 4 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_one (D:=3*(6*k+6)) (x:=4) (k:=(3*k+1)) (by decide) (by decide) (by omega) (by omega)
  rw [show (3*k+3) = ((3*k+1)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge6_9 (k : Nat) : (Eidx (3*(6*k+6)))^[1] (3*(6*k+6)-0) = 2 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge7_0 (k : Nat) : (Eidx (3*(6*k+7)))^[(3*k+3)] 0 = (3*(6*k+7)-2) := by
  have he : Eidx (3*(6*k+7)) 0 = 7 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_one (D:=3*(6*k+7)) (x:=7) (k:=(3*k+1)) (by decide) (by decide) (by omega) (by omega)
  rw [show (3*k+3) = ((3*k+1)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge7_1 (k : Nat) : (Eidx (3*(6*k+7)))^[(4*k+4)] 1 = (3*(6*k+7)-3) := by
  have he : Eidx (3*(6*k+7)) 1 = 5 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+7)) (x:=5) (k:=(2*k+1)) (by decide) (by decide) (by omega) (by omega)
  have hc : ¬ (5+9*(2*k+1)+jump (5+9*(2*k+1)) < 3*(6*k+7)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_false] at hh
  rw [show (4*k+4) = (2*(2*k+1)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  unfold jump <;> split_ifs <;> omega
theorem edge7_2 (k : Nat) : (Eidx (3*(6*k+7)))^[(4*k+3)] 2 = (3*(6*k+7)-6) := by
  have he : Eidx (3*(6*k+7)) 2 = 6 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+7)) (x:=6) (k:=(2*k+0)) (by decide) (by decide) (by omega) (by omega)
  have hc : (6+9*(2*k+0)+jump (6+9*(2*k+0)) < 3*(6*k+7)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_true] at hh
  rw [show (4*k+3) = (2*(2*k+0)+2)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge7_3 (k : Nat) : (Eidx (3*(6*k+7)))^[1] (3*(6*k+7)-6) = (3*(6*k+7)-0) := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge7_4 (k : Nat) : (Eidx (3*(6*k+7)))^[1] (3*(6*k+7)-5) = 1 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge7_5 (k : Nat) : (Eidx (3*(6*k+7)))^[1] (3*(6*k+7)-4) = (3*(6*k+7)-1) := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge7_6 (k : Nat) : (Eidx (3*(6*k+7)))^[1] (3*(6*k+7)-3) = 0 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge7_7 (k : Nat) : (Eidx (3*(6*k+7)))^[(4*k+4)] (3*(6*k+7)-2) = (3*(6*k+7)-4) := by
  have he : Eidx (3*(6*k+7)) (3*(6*k+7)-2) = 3 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+7)) (x:=3) (k:=(2*k+1)) (by decide) (by decide) (by omega) (by omega)
  have hc : ¬ (3+9*(2*k+1)+jump (3+9*(2*k+1)) < 3*(6*k+7)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_false] at hh
  rw [show (4*k+4) = (2*(2*k+1)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  unfold jump <;> split_ifs <;> omega
theorem edge7_8 (k : Nat) : (Eidx (3*(6*k+7)))^[(3*k+3)] (3*(6*k+7)-1) = (3*(6*k+7)-5) := by
  have he : Eidx (3*(6*k+7)) (3*(6*k+7)-1) = 4 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_one (D:=3*(6*k+7)) (x:=4) (k:=(3*k+1)) (by decide) (by decide) (by omega) (by omega)
  rw [show (3*k+3) = ((3*k+1)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge7_9 (k : Nat) : (Eidx (3*(6*k+7)))^[1] (3*(6*k+7)-0) = 2 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge8_0 (k : Nat) : (Eidx (3*(6*k+8)))^[(3*k+3)] 0 = (3*(6*k+8)-5) := by
  have he : Eidx (3*(6*k+8)) 0 = 7 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_one (D:=3*(6*k+8)) (x:=7) (k:=(3*k+1)) (by decide) (by decide) (by omega) (by omega)
  rw [show (3*k+3) = ((3*k+1)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge8_1 (k : Nat) : (Eidx (3*(6*k+8)))^[(4*k+4)] 1 = (3*(6*k+8)-6) := by
  have he : Eidx (3*(6*k+8)) 1 = 5 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+8)) (x:=5) (k:=(2*k+1)) (by decide) (by decide) (by omega) (by omega)
  have hc : ¬ (5+9*(2*k+1)+jump (5+9*(2*k+1)) < 3*(6*k+8)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_false] at hh
  rw [show (4*k+4) = (2*(2*k+1)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  unfold jump <;> split_ifs <;> omega
theorem edge8_2 (k : Nat) : (Eidx (3*(6*k+8)))^[(4*k+4)] 2 = (3*(6*k+8)-4) := by
  have he : Eidx (3*(6*k+8)) 2 = 6 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+8)) (x:=6) (k:=(2*k+1)) (by decide) (by decide) (by omega) (by omega)
  have hc : ¬ (6+9*(2*k+1)+jump (6+9*(2*k+1)) < 3*(6*k+8)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_false] at hh
  rw [show (4*k+4) = (2*(2*k+1)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  unfold jump <;> split_ifs <;> omega
theorem edge8_3 (k : Nat) : (Eidx (3*(6*k+8)))^[1] (3*(6*k+8)-6) = (3*(6*k+8)-0) := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge8_4 (k : Nat) : (Eidx (3*(6*k+8)))^[1] (3*(6*k+8)-5) = 1 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge8_5 (k : Nat) : (Eidx (3*(6*k+8)))^[1] (3*(6*k+8)-4) = (3*(6*k+8)-1) := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge8_6 (k : Nat) : (Eidx (3*(6*k+8)))^[1] (3*(6*k+8)-3) = 0 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge8_7 (k : Nat) : (Eidx (3*(6*k+8)))^[(4*k+5)] (3*(6*k+8)-2) = (3*(6*k+8)-3) := by
  have he : Eidx (3*(6*k+8)) (3*(6*k+8)-2) = 3 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+8)) (x:=3) (k:=(2*k+1)) (by decide) (by decide) (by omega) (by omega)
  have hc : (3+9*(2*k+1)+jump (3+9*(2*k+1)) < 3*(6*k+8)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_true] at hh
  rw [show (4*k+5) = (2*(2*k+1)+2)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge8_8 (k : Nat) : (Eidx (3*(6*k+8)))^[(3*k+4)] (3*(6*k+8)-1) = (3*(6*k+8)-2) := by
  have he : Eidx (3*(6*k+8)) (3*(6*k+8)-1) = 4 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_one (D:=3*(6*k+8)) (x:=4) (k:=(3*k+2)) (by decide) (by decide) (by omega) (by omega)
  rw [show (3*k+4) = ((3*k+2)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge8_9 (k : Nat) : (Eidx (3*(6*k+8)))^[1] (3*(6*k+8)-0) = 2 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge9_0 (k : Nat) : (Eidx (3*(6*k+9)))^[(3*k+4)] 0 = (3*(6*k+9)-2) := by
  have he : Eidx (3*(6*k+9)) 0 = 7 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_one (D:=3*(6*k+9)) (x:=7) (k:=(3*k+2)) (by decide) (by decide) (by omega) (by omega)
  rw [show (3*k+4) = ((3*k+2)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge9_1 (k : Nat) : (Eidx (3*(6*k+9)))^[(4*k+5)] 1 = (3*(6*k+9)-4) := by
  have he : Eidx (3*(6*k+9)) 1 = 5 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+9)) (x:=5) (k:=(2*k+1)) (by decide) (by decide) (by omega) (by omega)
  have hc : (5+9*(2*k+1)+jump (5+9*(2*k+1)) < 3*(6*k+9)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_true] at hh
  rw [show (4*k+5) = (2*(2*k+1)+2)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge9_2 (k : Nat) : (Eidx (3*(6*k+9)))^[(4*k+5)] 2 = (3*(6*k+9)-3) := by
  have he : Eidx (3*(6*k+9)) 2 = 6 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+9)) (x:=6) (k:=(2*k+1)) (by decide) (by decide) (by omega) (by omega)
  have hc : (6+9*(2*k+1)+jump (6+9*(2*k+1)) < 3*(6*k+9)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_true] at hh
  rw [show (4*k+5) = (2*(2*k+1)+2)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge9_3 (k : Nat) : (Eidx (3*(6*k+9)))^[1] (3*(6*k+9)-6) = (3*(6*k+9)-0) := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge9_4 (k : Nat) : (Eidx (3*(6*k+9)))^[1] (3*(6*k+9)-5) = 1 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge9_5 (k : Nat) : (Eidx (3*(6*k+9)))^[1] (3*(6*k+9)-4) = (3*(6*k+9)-1) := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge9_6 (k : Nat) : (Eidx (3*(6*k+9)))^[1] (3*(6*k+9)-3) = 0 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge9_7 (k : Nat) : (Eidx (3*(6*k+9)))^[(4*k+5)] (3*(6*k+9)-2) = (3*(6*k+9)-6) := by
  have he : Eidx (3*(6*k+9)) (3*(6*k+9)-2) = 3 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+9)) (x:=3) (k:=(2*k+1)) (by decide) (by decide) (by omega) (by omega)
  have hc : (3+9*(2*k+1)+jump (3+9*(2*k+1)) < 3*(6*k+9)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_true] at hh
  rw [show (4*k+5) = (2*(2*k+1)+2)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge9_8 (k : Nat) : (Eidx (3*(6*k+9)))^[(3*k+4)] (3*(6*k+9)-1) = (3*(6*k+9)-5) := by
  have he : Eidx (3*(6*k+9)) (3*(6*k+9)-1) = 4 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_one (D:=3*(6*k+9)) (x:=4) (k:=(3*k+2)) (by decide) (by decide) (by omega) (by omega)
  rw [show (3*k+4) = ((3*k+2)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge9_9 (k : Nat) : (Eidx (3*(6*k+9)))^[1] (3*(6*k+9)-0) = 2 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge10_0 (k : Nat) : (Eidx (3*(6*k+10)))^[(3*k+4)] 0 = (3*(6*k+10)-5) := by
  have he : Eidx (3*(6*k+10)) 0 = 7 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_one (D:=3*(6*k+10)) (x:=7) (k:=(3*k+2)) (by decide) (by decide) (by omega) (by omega)
  rw [show (3*k+4) = ((3*k+2)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge10_1 (k : Nat) : (Eidx (3*(6*k+10)))^[(4*k+6)] 1 = (3*(6*k+10)-3) := by
  have he : Eidx (3*(6*k+10)) 1 = 5 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+10)) (x:=5) (k:=(2*k+2)) (by decide) (by decide) (by omega) (by omega)
  have hc : ¬ (5+9*(2*k+2)+jump (5+9*(2*k+2)) < 3*(6*k+10)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_false] at hh
  rw [show (4*k+6) = (2*(2*k+2)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  unfold jump <;> split_ifs <;> omega
theorem edge10_2 (k : Nat) : (Eidx (3*(6*k+10)))^[(4*k+5)] 2 = (3*(6*k+10)-6) := by
  have he : Eidx (3*(6*k+10)) 2 = 6 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+10)) (x:=6) (k:=(2*k+1)) (by decide) (by decide) (by omega) (by omega)
  have hc : (6+9*(2*k+1)+jump (6+9*(2*k+1)) < 3*(6*k+10)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_true] at hh
  rw [show (4*k+5) = (2*(2*k+1)+2)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge10_3 (k : Nat) : (Eidx (3*(6*k+10)))^[1] (3*(6*k+10)-6) = (3*(6*k+10)-0) := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge10_4 (k : Nat) : (Eidx (3*(6*k+10)))^[1] (3*(6*k+10)-5) = 1 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge10_5 (k : Nat) : (Eidx (3*(6*k+10)))^[1] (3*(6*k+10)-4) = (3*(6*k+10)-1) := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge10_6 (k : Nat) : (Eidx (3*(6*k+10)))^[1] (3*(6*k+10)-3) = 0 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge10_7 (k : Nat) : (Eidx (3*(6*k+10)))^[(4*k+6)] (3*(6*k+10)-2) = (3*(6*k+10)-4) := by
  have he : Eidx (3*(6*k+10)) (3*(6*k+10)-2) = 3 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+10)) (x:=3) (k:=(2*k+2)) (by decide) (by decide) (by omega) (by omega)
  have hc : ¬ (3+9*(2*k+2)+jump (3+9*(2*k+2)) < 3*(6*k+10)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_false] at hh
  rw [show (4*k+6) = (2*(2*k+2)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  unfold jump <;> split_ifs <;> omega
theorem edge10_8 (k : Nat) : (Eidx (3*(6*k+10)))^[(3*k+5)] (3*(6*k+10)-1) = (3*(6*k+10)-2) := by
  have he : Eidx (3*(6*k+10)) (3*(6*k+10)-1) = 4 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_one (D:=3*(6*k+10)) (x:=4) (k:=(3*k+3)) (by decide) (by decide) (by omega) (by omega)
  rw [show (3*k+5) = ((3*k+3)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge10_9 (k : Nat) : (Eidx (3*(6*k+10)))^[1] (3*(6*k+10)-0) = 2 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge11_0 (k : Nat) : (Eidx (3*(6*k+11)))^[(3*k+5)] 0 = (3*(6*k+11)-2) := by
  have he : Eidx (3*(6*k+11)) 0 = 7 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_one (D:=3*(6*k+11)) (x:=7) (k:=(3*k+3)) (by decide) (by decide) (by omega) (by omega)
  rw [show (3*k+5) = ((3*k+3)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge11_1 (k : Nat) : (Eidx (3*(6*k+11)))^[(4*k+6)] 1 = (3*(6*k+11)-6) := by
  have he : Eidx (3*(6*k+11)) 1 = 5 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+11)) (x:=5) (k:=(2*k+2)) (by decide) (by decide) (by omega) (by omega)
  have hc : ¬ (5+9*(2*k+2)+jump (5+9*(2*k+2)) < 3*(6*k+11)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_false] at hh
  rw [show (4*k+6) = (2*(2*k+2)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  unfold jump <;> split_ifs <;> omega
theorem edge11_2 (k : Nat) : (Eidx (3*(6*k+11)))^[(4*k+6)] 2 = (3*(6*k+11)-4) := by
  have he : Eidx (3*(6*k+11)) 2 = 6 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+11)) (x:=6) (k:=(2*k+2)) (by decide) (by decide) (by omega) (by omega)
  have hc : ¬ (6+9*(2*k+2)+jump (6+9*(2*k+2)) < 3*(6*k+11)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_false] at hh
  rw [show (4*k+6) = (2*(2*k+2)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  unfold jump <;> split_ifs <;> omega
theorem edge11_3 (k : Nat) : (Eidx (3*(6*k+11)))^[1] (3*(6*k+11)-6) = (3*(6*k+11)-0) := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge11_4 (k : Nat) : (Eidx (3*(6*k+11)))^[1] (3*(6*k+11)-5) = 1 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge11_5 (k : Nat) : (Eidx (3*(6*k+11)))^[1] (3*(6*k+11)-4) = (3*(6*k+11)-1) := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge11_6 (k : Nat) : (Eidx (3*(6*k+11)))^[1] (3*(6*k+11)-3) = 0 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
theorem edge11_7 (k : Nat) : (Eidx (3*(6*k+11)))^[(4*k+7)] (3*(6*k+11)-2) = (3*(6*k+11)-3) := by
  have he : Eidx (3*(6*k+11)) (3*(6*k+11)-2) = 3 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_pair (D:=3*(6*k+11)) (x:=3) (k:=(2*k+2)) (by decide) (by decide) (by omega) (by omega)
  have hc : (3+9*(2*k+2)+jump (3+9*(2*k+2)) < 3*(6*k+11)-6) := by
    unfold jump; split_ifs <;> omega
  simp only [hc,ite_true] at hh
  rw [show (4*k+7) = (2*(2*k+2)+2)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge11_8 (k : Nat) : (Eidx (3*(6*k+11)))^[(3*k+5)] (3*(6*k+11)-1) = (3*(6*k+11)-5) := by
  have he : Eidx (3*(6*k+11)) (3*(6*k+11)-1) = 4 := by simp (disch := omega) only [Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
  have hh := first_one (D:=3*(6*k+11)) (x:=4) (k:=(3*k+3)) (by decide) (by decide) (by omega) (by omega)
  rw [show (3*k+5) = ((3*k+3)+1)+1 by omega,Function.iterate_succ_apply,he,hh]
  omega
theorem edge11_9 (k : Nat) : (Eidx (3*(6*k+11)))^[1] (3*(6*k+11)-0) = 2 := by
  simp (disch := omega) only [Function.iterate_one,Eidx,ite_true,ite_false,ite_eq_left,ite_eq_right] <;> omega
#print axioms edge6_0
#print axioms edge7_1
#print axioms edge10_7
end Weighted511
