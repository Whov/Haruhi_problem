import Weighted511
import ExtendPeriod511
open Function
namespace Cycles511
open Chart511 Weighted511 ExtendPeriod511
theorem hop {f : Nat → Nat} {a b x y z : Nat}
    (ha : f^[a] x = y) (hb : f^[b] y = z) :
    f^[a+b] x = z := by rw [Nat.add_comm,Function.iterate_add_apply,ha,hb]
theorem of_divides {α : Type} {f : α → α} {l P : Nat} {x : α}
    (h : f^[l] x = x) (hd : l ∣ P) : f^[P] x = x := by
  obtain ⟨m,rfl⟩ := hd
  rw [Function.iterate_mul]
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',ih,h]
theorem fin_iter (D : Nat) (hD : 12≤D) (m : Nat) (x : Fin (D+1)) :
    ((onFin D hD)^[m] x).val = (Eidx D)^[m] x.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change Eidx D (((onFin D hD)^[m] x).val) = _
    rw [ih]

def period6 (k : Nat) := (18*k+19)
theorem cycle6_0 (k : Nat) : (Eidx (3*(6*k+6)))^[18*k+19] 0 = 0 := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge6_0 k) (edge6_4 k)) (edge6_1 k)) (edge6_5 k)) (edge6_8 k)) (edge6_7 k)) (edge6_3 k)) (edge6_9 k)) (edge6_2 k)) (edge6_6 k)
  simpa only [show ((3*k+2))+(1)+((4*k+3))+(1)+((3*k+3))+((4*k+3))+(1)+(1)+((4*k+3))+(1) = 18*k+19 by omega] using h
theorem fix6_0 (k : Nat) : (Eidx (3*(6*k+6)))^[period6 k] 0 = 0 := by
  apply of_divides (cycle6_0 k)
  unfold period6
  exact Nat.dvd_refl _
theorem cycle6_1 (k : Nat) : (Eidx (3*(6*k+6)))^[18*k+19] 1 = 1 := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge6_1 k) (edge6_5 k)) (edge6_8 k)) (edge6_7 k)) (edge6_3 k)) (edge6_9 k)) (edge6_2 k)) (edge6_6 k)) (edge6_0 k)) (edge6_4 k)
  simpa only [show ((4*k+3))+(1)+((3*k+3))+((4*k+3))+(1)+(1)+((4*k+3))+(1)+((3*k+2))+(1) = 18*k+19 by omega] using h
theorem fix6_1 (k : Nat) : (Eidx (3*(6*k+6)))^[period6 k] 1 = 1 := by
  apply of_divides (cycle6_1 k)
  unfold period6
  exact Nat.dvd_refl _
theorem cycle6_2 (k : Nat) : (Eidx (3*(6*k+6)))^[18*k+19] 2 = 2 := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge6_2 k) (edge6_6 k)) (edge6_0 k)) (edge6_4 k)) (edge6_1 k)) (edge6_5 k)) (edge6_8 k)) (edge6_7 k)) (edge6_3 k)) (edge6_9 k)
  simpa only [show ((4*k+3))+(1)+((3*k+2))+(1)+((4*k+3))+(1)+((3*k+3))+((4*k+3))+(1)+(1) = 18*k+19 by omega] using h
theorem fix6_2 (k : Nat) : (Eidx (3*(6*k+6)))^[period6 k] 2 = 2 := by
  apply of_divides (cycle6_2 k)
  unfold period6
  exact Nat.dvd_refl _
theorem cycle6_3 (k : Nat) : (Eidx (3*(6*k+6)))^[18*k+19] (3*(6*k+6)-6) = (3*(6*k+6)-6) := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge6_3 k) (edge6_9 k)) (edge6_2 k)) (edge6_6 k)) (edge6_0 k)) (edge6_4 k)) (edge6_1 k)) (edge6_5 k)) (edge6_8 k)) (edge6_7 k)
  simpa only [show (1)+(1)+((4*k+3))+(1)+((3*k+2))+(1)+((4*k+3))+(1)+((3*k+3))+((4*k+3)) = 18*k+19 by omega] using h
theorem fix6_3 (k : Nat) : (Eidx (3*(6*k+6)))^[period6 k] (3*(6*k+6)-6) = (3*(6*k+6)-6) := by
  apply of_divides (cycle6_3 k)
  unfold period6
  exact Nat.dvd_refl _
theorem cycle6_4 (k : Nat) : (Eidx (3*(6*k+6)))^[18*k+19] (3*(6*k+6)-5) = (3*(6*k+6)-5) := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge6_4 k) (edge6_1 k)) (edge6_5 k)) (edge6_8 k)) (edge6_7 k)) (edge6_3 k)) (edge6_9 k)) (edge6_2 k)) (edge6_6 k)) (edge6_0 k)
  simpa only [show (1)+((4*k+3))+(1)+((3*k+3))+((4*k+3))+(1)+(1)+((4*k+3))+(1)+((3*k+2)) = 18*k+19 by omega] using h
theorem fix6_4 (k : Nat) : (Eidx (3*(6*k+6)))^[period6 k] (3*(6*k+6)-5) = (3*(6*k+6)-5) := by
  apply of_divides (cycle6_4 k)
  unfold period6
  exact Nat.dvd_refl _
theorem cycle6_5 (k : Nat) : (Eidx (3*(6*k+6)))^[18*k+19] (3*(6*k+6)-4) = (3*(6*k+6)-4) := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge6_5 k) (edge6_8 k)) (edge6_7 k)) (edge6_3 k)) (edge6_9 k)) (edge6_2 k)) (edge6_6 k)) (edge6_0 k)) (edge6_4 k)) (edge6_1 k)
  simpa only [show (1)+((3*k+3))+((4*k+3))+(1)+(1)+((4*k+3))+(1)+((3*k+2))+(1)+((4*k+3)) = 18*k+19 by omega] using h
theorem fix6_5 (k : Nat) : (Eidx (3*(6*k+6)))^[period6 k] (3*(6*k+6)-4) = (3*(6*k+6)-4) := by
  apply of_divides (cycle6_5 k)
  unfold period6
  exact Nat.dvd_refl _
theorem cycle6_6 (k : Nat) : (Eidx (3*(6*k+6)))^[18*k+19] (3*(6*k+6)-3) = (3*(6*k+6)-3) := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge6_6 k) (edge6_0 k)) (edge6_4 k)) (edge6_1 k)) (edge6_5 k)) (edge6_8 k)) (edge6_7 k)) (edge6_3 k)) (edge6_9 k)) (edge6_2 k)
  simpa only [show (1)+((3*k+2))+(1)+((4*k+3))+(1)+((3*k+3))+((4*k+3))+(1)+(1)+((4*k+3)) = 18*k+19 by omega] using h
theorem fix6_6 (k : Nat) : (Eidx (3*(6*k+6)))^[period6 k] (3*(6*k+6)-3) = (3*(6*k+6)-3) := by
  apply of_divides (cycle6_6 k)
  unfold period6
  exact Nat.dvd_refl _
theorem cycle6_7 (k : Nat) : (Eidx (3*(6*k+6)))^[18*k+19] (3*(6*k+6)-2) = (3*(6*k+6)-2) := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge6_7 k) (edge6_3 k)) (edge6_9 k)) (edge6_2 k)) (edge6_6 k)) (edge6_0 k)) (edge6_4 k)) (edge6_1 k)) (edge6_5 k)) (edge6_8 k)
  simpa only [show ((4*k+3))+(1)+(1)+((4*k+3))+(1)+((3*k+2))+(1)+((4*k+3))+(1)+((3*k+3)) = 18*k+19 by omega] using h
theorem fix6_7 (k : Nat) : (Eidx (3*(6*k+6)))^[period6 k] (3*(6*k+6)-2) = (3*(6*k+6)-2) := by
  apply of_divides (cycle6_7 k)
  unfold period6
  exact Nat.dvd_refl _
theorem cycle6_8 (k : Nat) : (Eidx (3*(6*k+6)))^[18*k+19] (3*(6*k+6)-1) = (3*(6*k+6)-1) := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge6_8 k) (edge6_7 k)) (edge6_3 k)) (edge6_9 k)) (edge6_2 k)) (edge6_6 k)) (edge6_0 k)) (edge6_4 k)) (edge6_1 k)) (edge6_5 k)
  simpa only [show ((3*k+3))+((4*k+3))+(1)+(1)+((4*k+3))+(1)+((3*k+2))+(1)+((4*k+3))+(1) = 18*k+19 by omega] using h
theorem fix6_8 (k : Nat) : (Eidx (3*(6*k+6)))^[period6 k] (3*(6*k+6)-1) = (3*(6*k+6)-1) := by
  apply of_divides (cycle6_8 k)
  unfold period6
  exact Nat.dvd_refl _
theorem cycle6_9 (k : Nat) : (Eidx (3*(6*k+6)))^[18*k+19] (3*(6*k+6)-0) = (3*(6*k+6)-0) := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge6_9 k) (edge6_2 k)) (edge6_6 k)) (edge6_0 k)) (edge6_4 k)) (edge6_1 k)) (edge6_5 k)) (edge6_8 k)) (edge6_7 k)) (edge6_3 k)
  simpa only [show (1)+((4*k+3))+(1)+((3*k+2))+(1)+((4*k+3))+(1)+((3*k+3))+((4*k+3))+(1) = 18*k+19 by omega] using h
theorem fix6_9 (k : Nat) : (Eidx (3*(6*k+6)))^[period6 k] (3*(6*k+6)-0) = (3*(6*k+6)-0) := by
  apply of_divides (cycle6_9 k)
  unfold period6
  exact Nat.dvd_refl _
theorem period6_all (k : Nat) (x : Fin (3*(6*k+6)+1)) :
    (onFin (3*(6*k+6)) (by omega))^[period6 k] x = x := by
  apply period_from_edges _ _ (by omega)
  intro x h
  apply Fin.ext
  rw [fin_iter]
  unfold edge at h
  have xb := x.isLt
  have xs : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = (3*(6*k+6)-6) ∨ x.val = (3*(6*k+6)-5) ∨ x.val = (3*(6*k+6)-4) ∨ x.val = (3*(6*k+6)-3) ∨ x.val = (3*(6*k+6)-2) ∨ x.val = (3*(6*k+6)-1) ∨ x.val = (3*(6*k+6)-0) := by omega
  rcases xs with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · rw [h0]; exact fix6_0 k
  · rw [h1]; exact fix6_1 k
  · rw [h2]; exact fix6_2 k
  · rw [h3]; exact fix6_3 k
  · rw [h4]; exact fix6_4 k
  · rw [h5]; exact fix6_5 k
  · rw [h6]; exact fix6_6 k
  · rw [h7]; exact fix6_7 k
  · rw [h8]; exact fix6_8 k
  · rw [h9]; exact fix6_9 k
def period7 (k : Nat) := (Nat.lcm (14*k+17) (4*k+5))
theorem cycle7_0 (k : Nat) : (Eidx (3*(6*k+7)))^[14*k+17] 0 = 0 := by
  have h := hop (hop (hop (hop (hop (hop (edge7_0 k) (edge7_7 k)) (edge7_5 k)) (edge7_8 k)) (edge7_4 k)) (edge7_1 k)) (edge7_6 k)
  simpa only [show ((3*k+3))+((4*k+4))+(1)+((3*k+3))+(1)+((4*k+4))+(1) = 14*k+17 by omega] using h
theorem fix7_0 (k : Nat) : (Eidx (3*(6*k+7)))^[period7 k] 0 = 0 := by
  apply of_divides (cycle7_0 k)
  unfold period7
  exact Nat.dvd_lcm_left _ _
theorem cycle7_1 (k : Nat) : (Eidx (3*(6*k+7)))^[14*k+17] 1 = 1 := by
  have h := hop (hop (hop (hop (hop (hop (edge7_1 k) (edge7_6 k)) (edge7_0 k)) (edge7_7 k)) (edge7_5 k)) (edge7_8 k)) (edge7_4 k)
  simpa only [show ((4*k+4))+(1)+((3*k+3))+((4*k+4))+(1)+((3*k+3))+(1) = 14*k+17 by omega] using h
theorem fix7_1 (k : Nat) : (Eidx (3*(6*k+7)))^[period7 k] 1 = 1 := by
  apply of_divides (cycle7_1 k)
  unfold period7
  exact Nat.dvd_lcm_left _ _
theorem cycle7_2 (k : Nat) : (Eidx (3*(6*k+7)))^[4*k+5] 2 = 2 := by
  have h := hop (hop (edge7_2 k) (edge7_3 k)) (edge7_9 k)
  simpa only [show ((4*k+3))+(1)+(1) = 4*k+5 by omega] using h
theorem fix7_2 (k : Nat) : (Eidx (3*(6*k+7)))^[period7 k] 2 = 2 := by
  apply of_divides (cycle7_2 k)
  unfold period7
  exact Nat.dvd_lcm_right _ _
theorem cycle7_3 (k : Nat) : (Eidx (3*(6*k+7)))^[4*k+5] (3*(6*k+7)-6) = (3*(6*k+7)-6) := by
  have h := hop (hop (edge7_3 k) (edge7_9 k)) (edge7_2 k)
  simpa only [show (1)+(1)+((4*k+3)) = 4*k+5 by omega] using h
theorem fix7_3 (k : Nat) : (Eidx (3*(6*k+7)))^[period7 k] (3*(6*k+7)-6) = (3*(6*k+7)-6) := by
  apply of_divides (cycle7_3 k)
  unfold period7
  exact Nat.dvd_lcm_right _ _
theorem cycle7_4 (k : Nat) : (Eidx (3*(6*k+7)))^[14*k+17] (3*(6*k+7)-5) = (3*(6*k+7)-5) := by
  have h := hop (hop (hop (hop (hop (hop (edge7_4 k) (edge7_1 k)) (edge7_6 k)) (edge7_0 k)) (edge7_7 k)) (edge7_5 k)) (edge7_8 k)
  simpa only [show (1)+((4*k+4))+(1)+((3*k+3))+((4*k+4))+(1)+((3*k+3)) = 14*k+17 by omega] using h
theorem fix7_4 (k : Nat) : (Eidx (3*(6*k+7)))^[period7 k] (3*(6*k+7)-5) = (3*(6*k+7)-5) := by
  apply of_divides (cycle7_4 k)
  unfold period7
  exact Nat.dvd_lcm_left _ _
theorem cycle7_5 (k : Nat) : (Eidx (3*(6*k+7)))^[14*k+17] (3*(6*k+7)-4) = (3*(6*k+7)-4) := by
  have h := hop (hop (hop (hop (hop (hop (edge7_5 k) (edge7_8 k)) (edge7_4 k)) (edge7_1 k)) (edge7_6 k)) (edge7_0 k)) (edge7_7 k)
  simpa only [show (1)+((3*k+3))+(1)+((4*k+4))+(1)+((3*k+3))+((4*k+4)) = 14*k+17 by omega] using h
theorem fix7_5 (k : Nat) : (Eidx (3*(6*k+7)))^[period7 k] (3*(6*k+7)-4) = (3*(6*k+7)-4) := by
  apply of_divides (cycle7_5 k)
  unfold period7
  exact Nat.dvd_lcm_left _ _
theorem cycle7_6 (k : Nat) : (Eidx (3*(6*k+7)))^[14*k+17] (3*(6*k+7)-3) = (3*(6*k+7)-3) := by
  have h := hop (hop (hop (hop (hop (hop (edge7_6 k) (edge7_0 k)) (edge7_7 k)) (edge7_5 k)) (edge7_8 k)) (edge7_4 k)) (edge7_1 k)
  simpa only [show (1)+((3*k+3))+((4*k+4))+(1)+((3*k+3))+(1)+((4*k+4)) = 14*k+17 by omega] using h
theorem fix7_6 (k : Nat) : (Eidx (3*(6*k+7)))^[period7 k] (3*(6*k+7)-3) = (3*(6*k+7)-3) := by
  apply of_divides (cycle7_6 k)
  unfold period7
  exact Nat.dvd_lcm_left _ _
theorem cycle7_7 (k : Nat) : (Eidx (3*(6*k+7)))^[14*k+17] (3*(6*k+7)-2) = (3*(6*k+7)-2) := by
  have h := hop (hop (hop (hop (hop (hop (edge7_7 k) (edge7_5 k)) (edge7_8 k)) (edge7_4 k)) (edge7_1 k)) (edge7_6 k)) (edge7_0 k)
  simpa only [show ((4*k+4))+(1)+((3*k+3))+(1)+((4*k+4))+(1)+((3*k+3)) = 14*k+17 by omega] using h
theorem fix7_7 (k : Nat) : (Eidx (3*(6*k+7)))^[period7 k] (3*(6*k+7)-2) = (3*(6*k+7)-2) := by
  apply of_divides (cycle7_7 k)
  unfold period7
  exact Nat.dvd_lcm_left _ _
theorem cycle7_8 (k : Nat) : (Eidx (3*(6*k+7)))^[14*k+17] (3*(6*k+7)-1) = (3*(6*k+7)-1) := by
  have h := hop (hop (hop (hop (hop (hop (edge7_8 k) (edge7_4 k)) (edge7_1 k)) (edge7_6 k)) (edge7_0 k)) (edge7_7 k)) (edge7_5 k)
  simpa only [show ((3*k+3))+(1)+((4*k+4))+(1)+((3*k+3))+((4*k+4))+(1) = 14*k+17 by omega] using h
theorem fix7_8 (k : Nat) : (Eidx (3*(6*k+7)))^[period7 k] (3*(6*k+7)-1) = (3*(6*k+7)-1) := by
  apply of_divides (cycle7_8 k)
  unfold period7
  exact Nat.dvd_lcm_left _ _
theorem cycle7_9 (k : Nat) : (Eidx (3*(6*k+7)))^[4*k+5] (3*(6*k+7)-0) = (3*(6*k+7)-0) := by
  have h := hop (hop (edge7_9 k) (edge7_2 k)) (edge7_3 k)
  simpa only [show (1)+((4*k+3))+(1) = 4*k+5 by omega] using h
theorem fix7_9 (k : Nat) : (Eidx (3*(6*k+7)))^[period7 k] (3*(6*k+7)-0) = (3*(6*k+7)-0) := by
  apply of_divides (cycle7_9 k)
  unfold period7
  exact Nat.dvd_lcm_right _ _
theorem period7_all (k : Nat) (x : Fin (3*(6*k+7)+1)) :
    (onFin (3*(6*k+7)) (by omega))^[period7 k] x = x := by
  apply period_from_edges _ _ (by omega)
  intro x h
  apply Fin.ext
  rw [fin_iter]
  unfold edge at h
  have xb := x.isLt
  have xs : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = (3*(6*k+7)-6) ∨ x.val = (3*(6*k+7)-5) ∨ x.val = (3*(6*k+7)-4) ∨ x.val = (3*(6*k+7)-3) ∨ x.val = (3*(6*k+7)-2) ∨ x.val = (3*(6*k+7)-1) ∨ x.val = (3*(6*k+7)-0) := by omega
  rcases xs with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · rw [h0]; exact fix7_0 k
  · rw [h1]; exact fix7_1 k
  · rw [h2]; exact fix7_2 k
  · rw [h3]; exact fix7_3 k
  · rw [h4]; exact fix7_4 k
  · rw [h5]; exact fix7_5 k
  · rw [h6]; exact fix7_6 k
  · rw [h7]; exact fix7_7 k
  · rw [h8]; exact fix7_8 k
  · rw [h9]; exact fix7_9 k
def period8 (k : Nat) := (18*k+25)
theorem cycle8_0 (k : Nat) : (Eidx (3*(6*k+8)))^[18*k+25] 0 = 0 := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge8_0 k) (edge8_4 k)) (edge8_1 k)) (edge8_3 k)) (edge8_9 k)) (edge8_2 k)) (edge8_5 k)) (edge8_8 k)) (edge8_7 k)) (edge8_6 k)
  simpa only [show ((3*k+3))+(1)+((4*k+4))+(1)+(1)+((4*k+4))+(1)+((3*k+4))+((4*k+5))+(1) = 18*k+25 by omega] using h
theorem fix8_0 (k : Nat) : (Eidx (3*(6*k+8)))^[period8 k] 0 = 0 := by
  apply of_divides (cycle8_0 k)
  unfold period8
  exact Nat.dvd_refl _
theorem cycle8_1 (k : Nat) : (Eidx (3*(6*k+8)))^[18*k+25] 1 = 1 := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge8_1 k) (edge8_3 k)) (edge8_9 k)) (edge8_2 k)) (edge8_5 k)) (edge8_8 k)) (edge8_7 k)) (edge8_6 k)) (edge8_0 k)) (edge8_4 k)
  simpa only [show ((4*k+4))+(1)+(1)+((4*k+4))+(1)+((3*k+4))+((4*k+5))+(1)+((3*k+3))+(1) = 18*k+25 by omega] using h
theorem fix8_1 (k : Nat) : (Eidx (3*(6*k+8)))^[period8 k] 1 = 1 := by
  apply of_divides (cycle8_1 k)
  unfold period8
  exact Nat.dvd_refl _
theorem cycle8_2 (k : Nat) : (Eidx (3*(6*k+8)))^[18*k+25] 2 = 2 := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge8_2 k) (edge8_5 k)) (edge8_8 k)) (edge8_7 k)) (edge8_6 k)) (edge8_0 k)) (edge8_4 k)) (edge8_1 k)) (edge8_3 k)) (edge8_9 k)
  simpa only [show ((4*k+4))+(1)+((3*k+4))+((4*k+5))+(1)+((3*k+3))+(1)+((4*k+4))+(1)+(1) = 18*k+25 by omega] using h
theorem fix8_2 (k : Nat) : (Eidx (3*(6*k+8)))^[period8 k] 2 = 2 := by
  apply of_divides (cycle8_2 k)
  unfold period8
  exact Nat.dvd_refl _
theorem cycle8_3 (k : Nat) : (Eidx (3*(6*k+8)))^[18*k+25] (3*(6*k+8)-6) = (3*(6*k+8)-6) := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge8_3 k) (edge8_9 k)) (edge8_2 k)) (edge8_5 k)) (edge8_8 k)) (edge8_7 k)) (edge8_6 k)) (edge8_0 k)) (edge8_4 k)) (edge8_1 k)
  simpa only [show (1)+(1)+((4*k+4))+(1)+((3*k+4))+((4*k+5))+(1)+((3*k+3))+(1)+((4*k+4)) = 18*k+25 by omega] using h
theorem fix8_3 (k : Nat) : (Eidx (3*(6*k+8)))^[period8 k] (3*(6*k+8)-6) = (3*(6*k+8)-6) := by
  apply of_divides (cycle8_3 k)
  unfold period8
  exact Nat.dvd_refl _
theorem cycle8_4 (k : Nat) : (Eidx (3*(6*k+8)))^[18*k+25] (3*(6*k+8)-5) = (3*(6*k+8)-5) := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge8_4 k) (edge8_1 k)) (edge8_3 k)) (edge8_9 k)) (edge8_2 k)) (edge8_5 k)) (edge8_8 k)) (edge8_7 k)) (edge8_6 k)) (edge8_0 k)
  simpa only [show (1)+((4*k+4))+(1)+(1)+((4*k+4))+(1)+((3*k+4))+((4*k+5))+(1)+((3*k+3)) = 18*k+25 by omega] using h
theorem fix8_4 (k : Nat) : (Eidx (3*(6*k+8)))^[period8 k] (3*(6*k+8)-5) = (3*(6*k+8)-5) := by
  apply of_divides (cycle8_4 k)
  unfold period8
  exact Nat.dvd_refl _
theorem cycle8_5 (k : Nat) : (Eidx (3*(6*k+8)))^[18*k+25] (3*(6*k+8)-4) = (3*(6*k+8)-4) := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge8_5 k) (edge8_8 k)) (edge8_7 k)) (edge8_6 k)) (edge8_0 k)) (edge8_4 k)) (edge8_1 k)) (edge8_3 k)) (edge8_9 k)) (edge8_2 k)
  simpa only [show (1)+((3*k+4))+((4*k+5))+(1)+((3*k+3))+(1)+((4*k+4))+(1)+(1)+((4*k+4)) = 18*k+25 by omega] using h
theorem fix8_5 (k : Nat) : (Eidx (3*(6*k+8)))^[period8 k] (3*(6*k+8)-4) = (3*(6*k+8)-4) := by
  apply of_divides (cycle8_5 k)
  unfold period8
  exact Nat.dvd_refl _
theorem cycle8_6 (k : Nat) : (Eidx (3*(6*k+8)))^[18*k+25] (3*(6*k+8)-3) = (3*(6*k+8)-3) := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge8_6 k) (edge8_0 k)) (edge8_4 k)) (edge8_1 k)) (edge8_3 k)) (edge8_9 k)) (edge8_2 k)) (edge8_5 k)) (edge8_8 k)) (edge8_7 k)
  simpa only [show (1)+((3*k+3))+(1)+((4*k+4))+(1)+(1)+((4*k+4))+(1)+((3*k+4))+((4*k+5)) = 18*k+25 by omega] using h
theorem fix8_6 (k : Nat) : (Eidx (3*(6*k+8)))^[period8 k] (3*(6*k+8)-3) = (3*(6*k+8)-3) := by
  apply of_divides (cycle8_6 k)
  unfold period8
  exact Nat.dvd_refl _
theorem cycle8_7 (k : Nat) : (Eidx (3*(6*k+8)))^[18*k+25] (3*(6*k+8)-2) = (3*(6*k+8)-2) := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge8_7 k) (edge8_6 k)) (edge8_0 k)) (edge8_4 k)) (edge8_1 k)) (edge8_3 k)) (edge8_9 k)) (edge8_2 k)) (edge8_5 k)) (edge8_8 k)
  simpa only [show ((4*k+5))+(1)+((3*k+3))+(1)+((4*k+4))+(1)+(1)+((4*k+4))+(1)+((3*k+4)) = 18*k+25 by omega] using h
theorem fix8_7 (k : Nat) : (Eidx (3*(6*k+8)))^[period8 k] (3*(6*k+8)-2) = (3*(6*k+8)-2) := by
  apply of_divides (cycle8_7 k)
  unfold period8
  exact Nat.dvd_refl _
theorem cycle8_8 (k : Nat) : (Eidx (3*(6*k+8)))^[18*k+25] (3*(6*k+8)-1) = (3*(6*k+8)-1) := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge8_8 k) (edge8_7 k)) (edge8_6 k)) (edge8_0 k)) (edge8_4 k)) (edge8_1 k)) (edge8_3 k)) (edge8_9 k)) (edge8_2 k)) (edge8_5 k)
  simpa only [show ((3*k+4))+((4*k+5))+(1)+((3*k+3))+(1)+((4*k+4))+(1)+(1)+((4*k+4))+(1) = 18*k+25 by omega] using h
theorem fix8_8 (k : Nat) : (Eidx (3*(6*k+8)))^[period8 k] (3*(6*k+8)-1) = (3*(6*k+8)-1) := by
  apply of_divides (cycle8_8 k)
  unfold period8
  exact Nat.dvd_refl _
theorem cycle8_9 (k : Nat) : (Eidx (3*(6*k+8)))^[18*k+25] (3*(6*k+8)-0) = (3*(6*k+8)-0) := by
  have h := hop (hop (hop (hop (hop (hop (hop (hop (hop (edge8_9 k) (edge8_2 k)) (edge8_5 k)) (edge8_8 k)) (edge8_7 k)) (edge8_6 k)) (edge8_0 k)) (edge8_4 k)) (edge8_1 k)) (edge8_3 k)
  simpa only [show (1)+((4*k+4))+(1)+((3*k+4))+((4*k+5))+(1)+((3*k+3))+(1)+((4*k+4))+(1) = 18*k+25 by omega] using h
theorem fix8_9 (k : Nat) : (Eidx (3*(6*k+8)))^[period8 k] (3*(6*k+8)-0) = (3*(6*k+8)-0) := by
  apply of_divides (cycle8_9 k)
  unfold period8
  exact Nat.dvd_refl _
theorem period8_all (k : Nat) (x : Fin (3*(6*k+8)+1)) :
    (onFin (3*(6*k+8)) (by omega))^[period8 k] x = x := by
  apply period_from_edges _ _ (by omega)
  intro x h
  apply Fin.ext
  rw [fin_iter]
  unfold edge at h
  have xb := x.isLt
  have xs : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = (3*(6*k+8)-6) ∨ x.val = (3*(6*k+8)-5) ∨ x.val = (3*(6*k+8)-4) ∨ x.val = (3*(6*k+8)-3) ∨ x.val = (3*(6*k+8)-2) ∨ x.val = (3*(6*k+8)-1) ∨ x.val = (3*(6*k+8)-0) := by omega
  rcases xs with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · rw [h0]; exact fix8_0 k
  · rw [h1]; exact fix8_1 k
  · rw [h2]; exact fix8_2 k
  · rw [h3]; exact fix8_3 k
  · rw [h4]; exact fix8_4 k
  · rw [h5]; exact fix8_5 k
  · rw [h6]; exact fix8_6 k
  · rw [h7]; exact fix8_7 k
  · rw [h8]; exact fix8_8 k
  · rw [h9]; exact fix8_9 k
def period9 (k : Nat) := (Nat.lcm (11*k+17) (7*k+11))
theorem cycle9_0 (k : Nat) : (Eidx (3*(6*k+9)))^[11*k+17] 0 = 0 := by
  have h := hop (hop (hop (hop (hop (edge9_0 k) (edge9_7 k)) (edge9_3 k)) (edge9_9 k)) (edge9_2 k)) (edge9_6 k)
  simpa only [show ((3*k+4))+((4*k+5))+(1)+(1)+((4*k+5))+(1) = 11*k+17 by omega] using h
theorem fix9_0 (k : Nat) : (Eidx (3*(6*k+9)))^[period9 k] 0 = 0 := by
  apply of_divides (cycle9_0 k)
  unfold period9
  exact Nat.dvd_lcm_left _ _
theorem cycle9_1 (k : Nat) : (Eidx (3*(6*k+9)))^[7*k+11] 1 = 1 := by
  have h := hop (hop (hop (edge9_1 k) (edge9_5 k)) (edge9_8 k)) (edge9_4 k)
  simpa only [show ((4*k+5))+(1)+((3*k+4))+(1) = 7*k+11 by omega] using h
theorem fix9_1 (k : Nat) : (Eidx (3*(6*k+9)))^[period9 k] 1 = 1 := by
  apply of_divides (cycle9_1 k)
  unfold period9
  exact Nat.dvd_lcm_right _ _
theorem cycle9_2 (k : Nat) : (Eidx (3*(6*k+9)))^[11*k+17] 2 = 2 := by
  have h := hop (hop (hop (hop (hop (edge9_2 k) (edge9_6 k)) (edge9_0 k)) (edge9_7 k)) (edge9_3 k)) (edge9_9 k)
  simpa only [show ((4*k+5))+(1)+((3*k+4))+((4*k+5))+(1)+(1) = 11*k+17 by omega] using h
theorem fix9_2 (k : Nat) : (Eidx (3*(6*k+9)))^[period9 k] 2 = 2 := by
  apply of_divides (cycle9_2 k)
  unfold period9
  exact Nat.dvd_lcm_left _ _
theorem cycle9_3 (k : Nat) : (Eidx (3*(6*k+9)))^[11*k+17] (3*(6*k+9)-6) = (3*(6*k+9)-6) := by
  have h := hop (hop (hop (hop (hop (edge9_3 k) (edge9_9 k)) (edge9_2 k)) (edge9_6 k)) (edge9_0 k)) (edge9_7 k)
  simpa only [show (1)+(1)+((4*k+5))+(1)+((3*k+4))+((4*k+5)) = 11*k+17 by omega] using h
theorem fix9_3 (k : Nat) : (Eidx (3*(6*k+9)))^[period9 k] (3*(6*k+9)-6) = (3*(6*k+9)-6) := by
  apply of_divides (cycle9_3 k)
  unfold period9
  exact Nat.dvd_lcm_left _ _
theorem cycle9_4 (k : Nat) : (Eidx (3*(6*k+9)))^[7*k+11] (3*(6*k+9)-5) = (3*(6*k+9)-5) := by
  have h := hop (hop (hop (edge9_4 k) (edge9_1 k)) (edge9_5 k)) (edge9_8 k)
  simpa only [show (1)+((4*k+5))+(1)+((3*k+4)) = 7*k+11 by omega] using h
theorem fix9_4 (k : Nat) : (Eidx (3*(6*k+9)))^[period9 k] (3*(6*k+9)-5) = (3*(6*k+9)-5) := by
  apply of_divides (cycle9_4 k)
  unfold period9
  exact Nat.dvd_lcm_right _ _
theorem cycle9_5 (k : Nat) : (Eidx (3*(6*k+9)))^[7*k+11] (3*(6*k+9)-4) = (3*(6*k+9)-4) := by
  have h := hop (hop (hop (edge9_5 k) (edge9_8 k)) (edge9_4 k)) (edge9_1 k)
  simpa only [show (1)+((3*k+4))+(1)+((4*k+5)) = 7*k+11 by omega] using h
theorem fix9_5 (k : Nat) : (Eidx (3*(6*k+9)))^[period9 k] (3*(6*k+9)-4) = (3*(6*k+9)-4) := by
  apply of_divides (cycle9_5 k)
  unfold period9
  exact Nat.dvd_lcm_right _ _
theorem cycle9_6 (k : Nat) : (Eidx (3*(6*k+9)))^[11*k+17] (3*(6*k+9)-3) = (3*(6*k+9)-3) := by
  have h := hop (hop (hop (hop (hop (edge9_6 k) (edge9_0 k)) (edge9_7 k)) (edge9_3 k)) (edge9_9 k)) (edge9_2 k)
  simpa only [show (1)+((3*k+4))+((4*k+5))+(1)+(1)+((4*k+5)) = 11*k+17 by omega] using h
theorem fix9_6 (k : Nat) : (Eidx (3*(6*k+9)))^[period9 k] (3*(6*k+9)-3) = (3*(6*k+9)-3) := by
  apply of_divides (cycle9_6 k)
  unfold period9
  exact Nat.dvd_lcm_left _ _
theorem cycle9_7 (k : Nat) : (Eidx (3*(6*k+9)))^[11*k+17] (3*(6*k+9)-2) = (3*(6*k+9)-2) := by
  have h := hop (hop (hop (hop (hop (edge9_7 k) (edge9_3 k)) (edge9_9 k)) (edge9_2 k)) (edge9_6 k)) (edge9_0 k)
  simpa only [show ((4*k+5))+(1)+(1)+((4*k+5))+(1)+((3*k+4)) = 11*k+17 by omega] using h
theorem fix9_7 (k : Nat) : (Eidx (3*(6*k+9)))^[period9 k] (3*(6*k+9)-2) = (3*(6*k+9)-2) := by
  apply of_divides (cycle9_7 k)
  unfold period9
  exact Nat.dvd_lcm_left _ _
theorem cycle9_8 (k : Nat) : (Eidx (3*(6*k+9)))^[7*k+11] (3*(6*k+9)-1) = (3*(6*k+9)-1) := by
  have h := hop (hop (hop (edge9_8 k) (edge9_4 k)) (edge9_1 k)) (edge9_5 k)
  simpa only [show ((3*k+4))+(1)+((4*k+5))+(1) = 7*k+11 by omega] using h
theorem fix9_8 (k : Nat) : (Eidx (3*(6*k+9)))^[period9 k] (3*(6*k+9)-1) = (3*(6*k+9)-1) := by
  apply of_divides (cycle9_8 k)
  unfold period9
  exact Nat.dvd_lcm_right _ _
theorem cycle9_9 (k : Nat) : (Eidx (3*(6*k+9)))^[11*k+17] (3*(6*k+9)-0) = (3*(6*k+9)-0) := by
  have h := hop (hop (hop (hop (hop (edge9_9 k) (edge9_2 k)) (edge9_6 k)) (edge9_0 k)) (edge9_7 k)) (edge9_3 k)
  simpa only [show (1)+((4*k+5))+(1)+((3*k+4))+((4*k+5))+(1) = 11*k+17 by omega] using h
theorem fix9_9 (k : Nat) : (Eidx (3*(6*k+9)))^[period9 k] (3*(6*k+9)-0) = (3*(6*k+9)-0) := by
  apply of_divides (cycle9_9 k)
  unfold period9
  exact Nat.dvd_lcm_left _ _
theorem period9_all (k : Nat) (x : Fin (3*(6*k+9)+1)) :
    (onFin (3*(6*k+9)) (by omega))^[period9 k] x = x := by
  apply period_from_edges _ _ (by omega)
  intro x h
  apply Fin.ext
  rw [fin_iter]
  unfold edge at h
  have xb := x.isLt
  have xs : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = (3*(6*k+9)-6) ∨ x.val = (3*(6*k+9)-5) ∨ x.val = (3*(6*k+9)-4) ∨ x.val = (3*(6*k+9)-3) ∨ x.val = (3*(6*k+9)-2) ∨ x.val = (3*(6*k+9)-1) ∨ x.val = (3*(6*k+9)-0) := by omega
  rcases xs with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · rw [h0]; exact fix9_0 k
  · rw [h1]; exact fix9_1 k
  · rw [h2]; exact fix9_2 k
  · rw [h3]; exact fix9_3 k
  · rw [h4]; exact fix9_4 k
  · rw [h5]; exact fix9_5 k
  · rw [h6]; exact fix9_6 k
  · rw [h7]; exact fix9_7 k
  · rw [h8]; exact fix9_8 k
  · rw [h9]; exact fix9_9 k
def period10 (k : Nat) := (Nat.lcm (7*k+12) (4*k+7))
theorem cycle10_0 (k : Nat) : (Eidx (3*(6*k+10)))^[7*k+12] 0 = 0 := by
  have h := hop (hop (hop (edge10_0 k) (edge10_4 k)) (edge10_1 k)) (edge10_6 k)
  simpa only [show ((3*k+4))+(1)+((4*k+6))+(1) = 7*k+12 by omega] using h
theorem fix10_0 (k : Nat) : (Eidx (3*(6*k+10)))^[period10 k] 0 = 0 := by
  apply of_divides (cycle10_0 k)
  unfold period10
  exact Nat.dvd_lcm_left _ _
theorem cycle10_1 (k : Nat) : (Eidx (3*(6*k+10)))^[7*k+12] 1 = 1 := by
  have h := hop (hop (hop (edge10_1 k) (edge10_6 k)) (edge10_0 k)) (edge10_4 k)
  simpa only [show ((4*k+6))+(1)+((3*k+4))+(1) = 7*k+12 by omega] using h
theorem fix10_1 (k : Nat) : (Eidx (3*(6*k+10)))^[period10 k] 1 = 1 := by
  apply of_divides (cycle10_1 k)
  unfold period10
  exact Nat.dvd_lcm_left _ _
theorem cycle10_2 (k : Nat) : (Eidx (3*(6*k+10)))^[4*k+7] 2 = 2 := by
  have h := hop (hop (edge10_2 k) (edge10_3 k)) (edge10_9 k)
  simpa only [show ((4*k+5))+(1)+(1) = 4*k+7 by omega] using h
theorem fix10_2 (k : Nat) : (Eidx (3*(6*k+10)))^[period10 k] 2 = 2 := by
  apply of_divides (cycle10_2 k)
  unfold period10
  exact Nat.dvd_lcm_right _ _
theorem cycle10_3 (k : Nat) : (Eidx (3*(6*k+10)))^[4*k+7] (3*(6*k+10)-6) = (3*(6*k+10)-6) := by
  have h := hop (hop (edge10_3 k) (edge10_9 k)) (edge10_2 k)
  simpa only [show (1)+(1)+((4*k+5)) = 4*k+7 by omega] using h
theorem fix10_3 (k : Nat) : (Eidx (3*(6*k+10)))^[period10 k] (3*(6*k+10)-6) = (3*(6*k+10)-6) := by
  apply of_divides (cycle10_3 k)
  unfold period10
  exact Nat.dvd_lcm_right _ _
theorem cycle10_4 (k : Nat) : (Eidx (3*(6*k+10)))^[7*k+12] (3*(6*k+10)-5) = (3*(6*k+10)-5) := by
  have h := hop (hop (hop (edge10_4 k) (edge10_1 k)) (edge10_6 k)) (edge10_0 k)
  simpa only [show (1)+((4*k+6))+(1)+((3*k+4)) = 7*k+12 by omega] using h
theorem fix10_4 (k : Nat) : (Eidx (3*(6*k+10)))^[period10 k] (3*(6*k+10)-5) = (3*(6*k+10)-5) := by
  apply of_divides (cycle10_4 k)
  unfold period10
  exact Nat.dvd_lcm_left _ _
theorem cycle10_5 (k : Nat) : (Eidx (3*(6*k+10)))^[7*k+12] (3*(6*k+10)-4) = (3*(6*k+10)-4) := by
  have h := hop (hop (edge10_5 k) (edge10_8 k)) (edge10_7 k)
  simpa only [show (1)+((3*k+5))+((4*k+6)) = 7*k+12 by omega] using h
theorem fix10_5 (k : Nat) : (Eidx (3*(6*k+10)))^[period10 k] (3*(6*k+10)-4) = (3*(6*k+10)-4) := by
  apply of_divides (cycle10_5 k)
  unfold period10
  exact Nat.dvd_lcm_left _ _
theorem cycle10_6 (k : Nat) : (Eidx (3*(6*k+10)))^[7*k+12] (3*(6*k+10)-3) = (3*(6*k+10)-3) := by
  have h := hop (hop (hop (edge10_6 k) (edge10_0 k)) (edge10_4 k)) (edge10_1 k)
  simpa only [show (1)+((3*k+4))+(1)+((4*k+6)) = 7*k+12 by omega] using h
theorem fix10_6 (k : Nat) : (Eidx (3*(6*k+10)))^[period10 k] (3*(6*k+10)-3) = (3*(6*k+10)-3) := by
  apply of_divides (cycle10_6 k)
  unfold period10
  exact Nat.dvd_lcm_left _ _
theorem cycle10_7 (k : Nat) : (Eidx (3*(6*k+10)))^[7*k+12] (3*(6*k+10)-2) = (3*(6*k+10)-2) := by
  have h := hop (hop (edge10_7 k) (edge10_5 k)) (edge10_8 k)
  simpa only [show ((4*k+6))+(1)+((3*k+5)) = 7*k+12 by omega] using h
theorem fix10_7 (k : Nat) : (Eidx (3*(6*k+10)))^[period10 k] (3*(6*k+10)-2) = (3*(6*k+10)-2) := by
  apply of_divides (cycle10_7 k)
  unfold period10
  exact Nat.dvd_lcm_left _ _
theorem cycle10_8 (k : Nat) : (Eidx (3*(6*k+10)))^[7*k+12] (3*(6*k+10)-1) = (3*(6*k+10)-1) := by
  have h := hop (hop (edge10_8 k) (edge10_7 k)) (edge10_5 k)
  simpa only [show ((3*k+5))+((4*k+6))+(1) = 7*k+12 by omega] using h
theorem fix10_8 (k : Nat) : (Eidx (3*(6*k+10)))^[period10 k] (3*(6*k+10)-1) = (3*(6*k+10)-1) := by
  apply of_divides (cycle10_8 k)
  unfold period10
  exact Nat.dvd_lcm_left _ _
theorem cycle10_9 (k : Nat) : (Eidx (3*(6*k+10)))^[4*k+7] (3*(6*k+10)-0) = (3*(6*k+10)-0) := by
  have h := hop (hop (edge10_9 k) (edge10_2 k)) (edge10_3 k)
  simpa only [show (1)+((4*k+5))+(1) = 4*k+7 by omega] using h
theorem fix10_9 (k : Nat) : (Eidx (3*(6*k+10)))^[period10 k] (3*(6*k+10)-0) = (3*(6*k+10)-0) := by
  apply of_divides (cycle10_9 k)
  unfold period10
  exact Nat.dvd_lcm_right _ _
theorem period10_all (k : Nat) (x : Fin (3*(6*k+10)+1)) :
    (onFin (3*(6*k+10)) (by omega))^[period10 k] x = x := by
  apply period_from_edges _ _ (by omega)
  intro x h
  apply Fin.ext
  rw [fin_iter]
  unfold edge at h
  have xb := x.isLt
  have xs : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = (3*(6*k+10)-6) ∨ x.val = (3*(6*k+10)-5) ∨ x.val = (3*(6*k+10)-4) ∨ x.val = (3*(6*k+10)-3) ∨ x.val = (3*(6*k+10)-2) ∨ x.val = (3*(6*k+10)-1) ∨ x.val = (3*(6*k+10)-0) := by omega
  rcases xs with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · rw [h0]; exact fix10_0 k
  · rw [h1]; exact fix10_1 k
  · rw [h2]; exact fix10_2 k
  · rw [h3]; exact fix10_3 k
  · rw [h4]; exact fix10_4 k
  · rw [h5]; exact fix10_5 k
  · rw [h6]; exact fix10_6 k
  · rw [h7]; exact fix10_7 k
  · rw [h8]; exact fix10_8 k
  · rw [h9]; exact fix10_9 k
def period11 (k : Nat) := (Nat.lcm (7*k+13) (11*k+21))
theorem cycle11_0 (k : Nat) : (Eidx (3*(6*k+11)))^[7*k+13] 0 = 0 := by
  have h := hop (hop (edge11_0 k) (edge11_7 k)) (edge11_6 k)
  simpa only [show ((3*k+5))+((4*k+7))+(1) = 7*k+13 by omega] using h
theorem fix11_0 (k : Nat) : (Eidx (3*(6*k+11)))^[period11 k] 0 = 0 := by
  apply of_divides (cycle11_0 k)
  unfold period11
  exact Nat.dvd_lcm_left _ _
theorem cycle11_1 (k : Nat) : (Eidx (3*(6*k+11)))^[11*k+21] 1 = 1 := by
  have h := hop (hop (hop (hop (hop (hop (edge11_1 k) (edge11_3 k)) (edge11_9 k)) (edge11_2 k)) (edge11_5 k)) (edge11_8 k)) (edge11_4 k)
  simpa only [show ((4*k+6))+(1)+(1)+((4*k+6))+(1)+((3*k+5))+(1) = 11*k+21 by omega] using h
theorem fix11_1 (k : Nat) : (Eidx (3*(6*k+11)))^[period11 k] 1 = 1 := by
  apply of_divides (cycle11_1 k)
  unfold period11
  exact Nat.dvd_lcm_right _ _
theorem cycle11_2 (k : Nat) : (Eidx (3*(6*k+11)))^[11*k+21] 2 = 2 := by
  have h := hop (hop (hop (hop (hop (hop (edge11_2 k) (edge11_5 k)) (edge11_8 k)) (edge11_4 k)) (edge11_1 k)) (edge11_3 k)) (edge11_9 k)
  simpa only [show ((4*k+6))+(1)+((3*k+5))+(1)+((4*k+6))+(1)+(1) = 11*k+21 by omega] using h
theorem fix11_2 (k : Nat) : (Eidx (3*(6*k+11)))^[period11 k] 2 = 2 := by
  apply of_divides (cycle11_2 k)
  unfold period11
  exact Nat.dvd_lcm_right _ _
theorem cycle11_3 (k : Nat) : (Eidx (3*(6*k+11)))^[11*k+21] (3*(6*k+11)-6) = (3*(6*k+11)-6) := by
  have h := hop (hop (hop (hop (hop (hop (edge11_3 k) (edge11_9 k)) (edge11_2 k)) (edge11_5 k)) (edge11_8 k)) (edge11_4 k)) (edge11_1 k)
  simpa only [show (1)+(1)+((4*k+6))+(1)+((3*k+5))+(1)+((4*k+6)) = 11*k+21 by omega] using h
theorem fix11_3 (k : Nat) : (Eidx (3*(6*k+11)))^[period11 k] (3*(6*k+11)-6) = (3*(6*k+11)-6) := by
  apply of_divides (cycle11_3 k)
  unfold period11
  exact Nat.dvd_lcm_right _ _
theorem cycle11_4 (k : Nat) : (Eidx (3*(6*k+11)))^[11*k+21] (3*(6*k+11)-5) = (3*(6*k+11)-5) := by
  have h := hop (hop (hop (hop (hop (hop (edge11_4 k) (edge11_1 k)) (edge11_3 k)) (edge11_9 k)) (edge11_2 k)) (edge11_5 k)) (edge11_8 k)
  simpa only [show (1)+((4*k+6))+(1)+(1)+((4*k+6))+(1)+((3*k+5)) = 11*k+21 by omega] using h
theorem fix11_4 (k : Nat) : (Eidx (3*(6*k+11)))^[period11 k] (3*(6*k+11)-5) = (3*(6*k+11)-5) := by
  apply of_divides (cycle11_4 k)
  unfold period11
  exact Nat.dvd_lcm_right _ _
theorem cycle11_5 (k : Nat) : (Eidx (3*(6*k+11)))^[11*k+21] (3*(6*k+11)-4) = (3*(6*k+11)-4) := by
  have h := hop (hop (hop (hop (hop (hop (edge11_5 k) (edge11_8 k)) (edge11_4 k)) (edge11_1 k)) (edge11_3 k)) (edge11_9 k)) (edge11_2 k)
  simpa only [show (1)+((3*k+5))+(1)+((4*k+6))+(1)+(1)+((4*k+6)) = 11*k+21 by omega] using h
theorem fix11_5 (k : Nat) : (Eidx (3*(6*k+11)))^[period11 k] (3*(6*k+11)-4) = (3*(6*k+11)-4) := by
  apply of_divides (cycle11_5 k)
  unfold period11
  exact Nat.dvd_lcm_right _ _
theorem cycle11_6 (k : Nat) : (Eidx (3*(6*k+11)))^[7*k+13] (3*(6*k+11)-3) = (3*(6*k+11)-3) := by
  have h := hop (hop (edge11_6 k) (edge11_0 k)) (edge11_7 k)
  simpa only [show (1)+((3*k+5))+((4*k+7)) = 7*k+13 by omega] using h
theorem fix11_6 (k : Nat) : (Eidx (3*(6*k+11)))^[period11 k] (3*(6*k+11)-3) = (3*(6*k+11)-3) := by
  apply of_divides (cycle11_6 k)
  unfold period11
  exact Nat.dvd_lcm_left _ _
theorem cycle11_7 (k : Nat) : (Eidx (3*(6*k+11)))^[7*k+13] (3*(6*k+11)-2) = (3*(6*k+11)-2) := by
  have h := hop (hop (edge11_7 k) (edge11_6 k)) (edge11_0 k)
  simpa only [show ((4*k+7))+(1)+((3*k+5)) = 7*k+13 by omega] using h
theorem fix11_7 (k : Nat) : (Eidx (3*(6*k+11)))^[period11 k] (3*(6*k+11)-2) = (3*(6*k+11)-2) := by
  apply of_divides (cycle11_7 k)
  unfold period11
  exact Nat.dvd_lcm_left _ _
theorem cycle11_8 (k : Nat) : (Eidx (3*(6*k+11)))^[11*k+21] (3*(6*k+11)-1) = (3*(6*k+11)-1) := by
  have h := hop (hop (hop (hop (hop (hop (edge11_8 k) (edge11_4 k)) (edge11_1 k)) (edge11_3 k)) (edge11_9 k)) (edge11_2 k)) (edge11_5 k)
  simpa only [show ((3*k+5))+(1)+((4*k+6))+(1)+(1)+((4*k+6))+(1) = 11*k+21 by omega] using h
theorem fix11_8 (k : Nat) : (Eidx (3*(6*k+11)))^[period11 k] (3*(6*k+11)-1) = (3*(6*k+11)-1) := by
  apply of_divides (cycle11_8 k)
  unfold period11
  exact Nat.dvd_lcm_right _ _
theorem cycle11_9 (k : Nat) : (Eidx (3*(6*k+11)))^[11*k+21] (3*(6*k+11)-0) = (3*(6*k+11)-0) := by
  have h := hop (hop (hop (hop (hop (hop (edge11_9 k) (edge11_2 k)) (edge11_5 k)) (edge11_8 k)) (edge11_4 k)) (edge11_1 k)) (edge11_3 k)
  simpa only [show (1)+((4*k+6))+(1)+((3*k+5))+(1)+((4*k+6))+(1) = 11*k+21 by omega] using h
theorem fix11_9 (k : Nat) : (Eidx (3*(6*k+11)))^[period11 k] (3*(6*k+11)-0) = (3*(6*k+11)-0) := by
  apply of_divides (cycle11_9 k)
  unfold period11
  exact Nat.dvd_lcm_right _ _
theorem period11_all (k : Nat) (x : Fin (3*(6*k+11)+1)) :
    (onFin (3*(6*k+11)) (by omega))^[period11 k] x = x := by
  apply period_from_edges _ _ (by omega)
  intro x h
  apply Fin.ext
  rw [fin_iter]
  unfold edge at h
  have xb := x.isLt
  have xs : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = (3*(6*k+11)-6) ∨ x.val = (3*(6*k+11)-5) ∨ x.val = (3*(6*k+11)-4) ∨ x.val = (3*(6*k+11)-3) ∨ x.val = (3*(6*k+11)-2) ∨ x.val = (3*(6*k+11)-1) ∨ x.val = (3*(6*k+11)-0) := by omega
  rcases xs with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · rw [h0]; exact fix11_0 k
  · rw [h1]; exact fix11_1 k
  · rw [h2]; exact fix11_2 k
  · rw [h3]; exact fix11_3 k
  · rw [h4]; exact fix11_4 k
  · rw [h5]; exact fix11_5 k
  · rw [h6]; exact fix11_6 k
  · rw [h7]; exact fix11_7 k
  · rw [h8]; exact fix11_8 k
  · rw [h9]; exact fix11_9 k
#print axioms period6_all
#print axioms period9_all
#print axioms period11_all
end Cycles511
