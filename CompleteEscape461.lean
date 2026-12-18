import Escape460
namespace CompleteEscape461
open Escape460

theorem zero_other_move (x : α) (p : List α) (y z a : α) (t : Nat) :
    move (x :: p ++ [y,z]) a 0 t = seam t (a :: z :: x :: p ++ [y]) := by
  unfold move
  rw [show (x :: p ++ [y,z]).length - 1 - 0 = (x :: p ++ [y]).length by simp]
  rw [show x :: p ++ [y,z] = (x :: p ++ [y]) ++ [z] by simp [List.append_assoc], List.rotate_append_length_eq]
  rfl

theorem hit0 (x : α) (p : List α) (y z a : α) :
    (atOffset (x :: p ++ [y,z]) a 0).rotate (p.length+3) =
      atOffset (p ++ [y,a,x]) z (p.length+1) := by
  have h : atOffset (p ++ [y,a,x]) z (p.length+1) = [a,x] ++ (p ++ [y]) ++ [z] := by
    simpa [List.append_assoc] using cut (p ++ [y]) [a,x] z
  rw [h]
  simp only [atOffset,List.rotate_zero]
  rw [show (x :: p ++ [y,z]) ++ [a] = (x :: p ++ [y,z]) ++ [a] by rfl]
  rw [show p.length+3 = (x :: p ++ [y,z]).length by simp]
  rw [List.rotate_append_length_eq]
  simp [List.append_assoc]

theorem hit1 (x : α) (p : List α) (y z a : α) :
    (atOffset (x :: p ++ [y,z]) a 0).rotate 1 =
      atOffset (p ++ [y,z,a]) x 0 := by
  simp [atOffset,List.rotate_cons_succ,List.append_assoc]

theorem hit2 (x : α) (p : List α) (y z a : α) :
    atOffset (x :: p ++ [y,z]) a 1 =
      atOffset (p ++ [y,z,x]) a 0 := by
  simp [atOffset,List.rotate_cons_succ,List.append_assoc]

theorem hit3 (x : α) (p : List α) (y z a : α) :
    (atOffset (x :: p ++ [y,z]) a 1).rotate (p.length+2) =
      atOffset (p ++ [y,x,a]) z (p.length+1) := by
  have h : atOffset (p ++ [y,x,a]) z (p.length+1) =
      [x,a] ++ (p ++ [y]) ++ [z] := by
    simpa [List.append_assoc] using cut (p ++ [y]) [x,a] z
  rw [h]
  simp only [atOffset,List.cons_append,List.rotate_cons_succ,List.rotate_zero]
  rw [show p ++ [y,z] ++ [x] ++ [a] = (p ++ [y,z]) ++ [x,a] by simp [List.append_assoc]]
  rw [show p.length+2 = (p ++ [y,z]).length by simp,List.rotate_append_length_eq]
  simp [List.append_assoc]

theorem offsets (l d : ℕ) (hd : d ≤ 1) :
    l+1 < (l+4)-1-d ∧ 1 < (l+4)-1 ∧ 0 < (l+4)-1-d := by omega

def zeroSweep (p : List α) (b a : α) (j : Nat) :=
    p.rotate j ++ [b,a]

theorem zeroSweep_step (p : List α) (b a : α) (j : Nat)
    (hn : p ≠ []) :
    move (p.rotate j ++ [b]) a 0 4 = zeroSweep p b a (j+1) := by
  have hn' : p.rotate j ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp at hh
    exact hn hh
  cases he : p.rotate j with
  | nil => exact (hn' he).elim
  | cons x xs =>
    rw [zero_move]
    unfold zeroSweep
    rw [← List.rotate_rotate, he]
    simp [List.rotate_cons_succ,List.append_assoc]

theorem reject_overfull (p : List α) (b c z a : α) :
    atOffset (p ++ [b,c,z]) a 0 =
      atOffset ((z :: p ++ [c]).rotate (p.length+1) ++ [b]) a 2 := by
  have h : (z :: p ++ [c]).rotate (p.length+1) = c :: z :: p := by
    rw [show z :: p ++ [c] = (z :: p) ++ [c] by rfl]
    rw [show p.length+1 = (z :: p).length by simp,List.rotate_append_length_eq]
    rfl
  rw [h]
  simp [atOffset,List.rotate_cons_succ,List.append_assoc]

#print axioms zeroSweep_step
#print axioms reject_overfull

theorem medium_exit (n q c m : ℤ) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hn : 8 ≤ n) (hm : m ≤ n-3)
    (d : ℤ) (hd : 1 ≤ d) (hD : d ≤ 2) :
    price n q c m 2 + price n q c 0 d ≤ 5*c-q*(n-7) := by
  have hm' := mul_nonneg hq (show 0 ≤ n-3-m by linarith)
  rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl <;> unfold price <;>
    nlinarith [mul_nonneg hq (show 0 ≤ n-3 by linarith)]

theorem high_exit (n q c m j d : ℤ) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hm : m ≤ n-3) (hj : j ≤ n-3) (hd : 3 ≤ d)
    (hA : c ≤ q*(n-3)) :
    price n q c m 2 + price n q c j d ≤ 5*c-q*(n-7) := by
  have h1 := mul_nonneg hq (show 0 ≤ n-3-m by linarith)
  have h2 := mul_nonneg hq (show 0 ≤ n-3-j by linarith)
  have h3 := mul_nonneg (show 0 ≤ q*(n-3)-c by linarith) (show 0 ≤ d-3 by linarith)
  unfold price
  nlinarith

theorem zero_exit (n q c m d : ℤ) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hn : 8 ≤ n) (hm : m ≤ n-3) (hd : 2 ≤ d)
    (hA : c ≤ q*(n-3)) :
    price n q c m 2 + price n q c 0 0 + price n q c 0 d ≤ 5*c-q*(n-7) := by
  have h1 := mul_nonneg hq (show 0 ≤ n-3-m by linarith)
  have h2 := mul_nonneg (show 0 ≤ q*(n-3)-c by linarith) (show 0 ≤ d-2 by linarith)
  unfold price
  nlinarith [mul_nonneg hq (show 0 ≤ n-5 by linarith)]

theorem restart (g P q c : ℤ) (hg : 3 ≤ g) (hP : 7 ≤ P)
    (hq : 0 ≤ q) (hc : 0 ≤ c) (slope : c*(P+g-2) ≤ 2*q) :
    c*(P-g+2) + (5*c-q*(3*g-5)) ≤ 0 := by
  have h1 := mul_le_mul_of_nonneg_left (show P-g+7 ≤ 2*(P+g-2) by omega) hc
  have h2 := mul_le_mul_of_nonneg_left (show 4 ≤ 3*g-5 by omega) hq
  nlinarith

-- A covered sequence may reuse neither an exit nor its final payer.
theorem disjoint_pays (charges : List ℤ) (residual cap : ℤ)
    (h : ∀ x ∈ charges, x ≤ 0) (hr : residual ≤ cap) :
    charges.sum + residual ≤ cap := by
  have hn : charges.sum ≤ 0 := by
    induction charges with
    | nil => simp
    | cons x xs ih =>
      rw [List.sum_cons]
      have hx := h x (by simp)
      have hy := ih (fun y hy => h y (by simp [hy]))
      omega
  omega

theorem group_covers_run (g P q c M K w : ℤ)
    (hg : 3 ≤ g) (hP : 7 ≤ P) (hq : 0 ≤ q) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (slope : c*(P+g-2) ≤ 2*q) (hcount : 2*M ≤ (P+g-2)*K+(P-g+2))
    (hw : w ≤ 5*c-q*(3*g-5)) :
    2*c*M - 2*q*K + w ≤ 0 := by
  have h := charged_run c q (P+g-2) (P-g+2) M K hc hK hcount slope
  have h' := restart g P q c hg hP hq hc slope
  linarith

#print axioms disjoint_pays
#print axioms group_covers_run
#print axioms zero_other_move
#print axioms hit0
#print axioms hit1
#print axioms hit2
#print axioms hit3
#print axioms offsets
#print axioms medium_exit
#print axioms high_exit
#print axioms zero_exit
#print axioms restart
end CompleteEscape461
