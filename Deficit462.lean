import CompleteEscape461
namespace Deficit462
open Escape460 CompleteEscape461

theorem move_cut (p s : List α) (a : α) (d t : Nat) (h : s.length = d+1) :
    move (p ++ s) a d t = seam t (a :: (s ++ p)) := by
  unfold move
  rw [show (p ++ s).length - 1 - d = p.length by simp [h]]
  rw [List.rotate_append_length_eq]

theorem one_shapes (x : α) (p : List α) (b z a : α) (t : Nat) :
    move (p ++ [b,x,z]) a 1 t = seam t (a :: x :: z :: p ++ [b]) := by
  rw [show p ++ [b,x,z] = (p ++ [b]) ++ [x,z] by simp [List.append_assoc]]
  rw [move_cut _ _ _ _ _ (by simp)]
  rfl

theorem one0 (x : α) (p : List α) (b z a : α) :
    (atOffset (x :: p ++ [b,z]) a (p.length+2)).rotate 2 =
      atOffset (p ++ [b,a,z]) x 0 := by
  have h : atOffset (x :: p ++ [b,z]) a (p.length+2) = z :: x :: p ++ [b,a] := by
    simpa [List.append_assoc] using cut (x :: p ++ [b]) [z] a
  rw [h]
  simp [atOffset,List.rotate_cons_succ,List.append_assoc]

theorem one1 (x : α) (p : List α) (b z a : α) :
    (atOffset (x :: p ++ [b,z]) a 1).rotate (p.length+2) =
      atOffset (p ++ [b,x,a]) z (p.length+1) := by
  exact hit3 x p b z a

theorem one2 (x : α) (p : List α) (b z a : α) :
    move (p ++ [b,x,z]) a 1 2 = p ++ [b,x,z,a] := by
  rw [one_shapes]
  simp [seam,List.append_assoc]

theorem one3 (x : α) (p : List α) (b z a : α) :
    (atOffset (x :: p ++ [b,z]) a 0).rotate 1 =
      atOffset (p ++ [b,z,a]) x 0 := by exact hit1 x p b z a

theorem one4 (x : α) (p : List α) (b z a : α) :
    atOffset (x :: p ++ [b,z]) a 1 =
      atOffset (p ++ [b,z,x]) a 0 := by exact hit2 x p b z a

theorem zero0 (x y : α) (p : List α) (b z a : α) :
    (atOffset (x :: y :: p ++ [b,z]) a 1).rotate (p.length+3) =
      atOffset (p ++ [b,x,a,y]) z (p.length+1) := by
  have h : atOffset (p ++ [b,x,a,y]) z (p.length+1) = [x,a,y] ++ (p ++ [b]) ++ [z] := by
    simpa [List.append_assoc] using cut (p ++ [b]) [x,a,y] z
  rw [h]
  simp only [atOffset,List.cons_append,List.rotate_cons_succ,List.rotate_zero]
  rw [show p ++ [b,z] ++ [x] ++ [a] ++ [y] = (p ++ [b,z]) ++ [x,a,y] by simp [List.append_assoc]]
  rw [show p.length+2 = (p ++ [b,z]).length by simp,List.rotate_append_length_eq]
  simp [List.append_assoc]

theorem zero3 (x y : α) (p : List α) (b z a : α) :
    (atOffset (x :: y :: p ++ [b,z]) a 2).rotate (p.length+2) =
      atOffset (p ++ [b,x,y,a]) z (p.length+1) := by
  have h : atOffset (p ++ [b,x,y,a]) z (p.length+1) = [x,y,a] ++ (p ++ [b]) ++ [z] := by
    simpa [List.append_assoc] using cut (p ++ [b]) [x,y,a] z
  rw [h]
  simp only [atOffset,List.cons_append,List.rotate_cons_succ,List.rotate_zero]
  rw [show p ++ [b,z] ++ [x] ++ [y] ++ [a] = (p ++ [b,z]) ++ [x,y,a] by simp [List.append_assoc]]
  rw [show p.length+2 = (p ++ [b,z]).length by simp,List.rotate_append_length_eq]
  simp [List.append_assoc]

-- A price departs the binary grammar with these possible local payments.
inductive TollCase where
  | singleOne | singleHeavy | shortFour | shortOther
  | zeroThen (m d : ℤ) | oneThen (m d : ℤ)

def TollCase.valid (n : ℤ) : TollCase → Prop
  | .zeroThen m d => (m = 0 ∧ 2 ≤ d) ∨ (m ≤ n-3 ∧ 3 ≤ d)
  | .oneThen m d => m ≤ n-3 ∧ 2 ≤ d
  | _ => True

def TollCase.score (n q c : ℤ) : TollCase → ℤ
  | .singleOne => price n q c 0 1
  | .singleHeavy => price n q c (n-3) 3
  | .shortFour => price n q c (n-6) 2
  | .shortOther => price n q c 0 2
  | .zeroThen m d => price n q c m 0 + price n q c 0 d
  | .oneThen m d => price n q c m 1 + price n q c 0 d

theorem local_price (n q c : ℤ) (hq : 0 ≤ q) (hc : 0 ≤ c) (hn : 11 ≤ n)
    (hnc : c ≤ q*(n-3)) (x : TollCase) (hx : x.valid n) :
    x.score n q c ≤ 5*c-4*q := by
  have h1 := mul_nonneg hq (show 0 ≤ n-11 by linarith)
  have h2 := mul_nonneg hq (show 0 ≤ n-8 by linarith)
  cases x with
  | singleOne | singleHeavy | shortFour | shortOther =>
    simp [TollCase.score,price]
    nlinarith
  | zeroThen m d =>
    simp only [TollCase.valid] at hx
    rcases hx with ⟨rfl,hd⟩ | ⟨hm,hd⟩
    · have h3 := mul_nonneg (show 0 ≤ q*(n-3)-c by linarith) (show 0 ≤ d-2 by linarith)
      simp [TollCase.score,price]; nlinarith
    · have h3 := mul_nonneg (show 0 ≤ q*(n-3)-c by linarith) (show 0 ≤ d-3 by linarith)
      have h4 := mul_nonneg hq (show 0 ≤ n-3-m by linarith)
      simp [TollCase.score,price]; nlinarith
  | oneThen m d =>
    obtain ⟨hm,hd⟩ := hx
    have h3 := mul_nonneg (show 0 ≤ q*(n-3)-c by linarith) (show 0 ≤ d-2 by linarith)
    have h4 := mul_nonneg hq (show 0 ≤ n-3-m by linarith)
    simp [TollCase.score,price]; nlinarith

theorem toll_after_extra (g P q c : ℤ)
    (h : c*(P-g+9) ≤ 2*q) :
    c*(P-g+2) + (5*c-4*q) + (2*c+2*q) ≤ 0 := by nlinarith

theorem other_price (n q c : ℤ) (hq : 0 ≤ q) (hc : 0 ≤ c) (hn : 14 ≤ n)
    (hnc : c ≤ q*(n-3)) (x : TollCase) (hx : x.valid n)
    (hne : x ≠ .shortFour) :
    x.score n q c ≤ 5*c-q*(n-7) := by
  have h2 := mul_nonneg hq (show 0 ≤ n-5 by linarith)
  cases x with
  | shortFour => contradiction
  | singleOne | singleHeavy | shortOther =>
    simp [TollCase.score,price]
    nlinarith
  | zeroThen m d =>
    simp only [TollCase.valid] at hx
    rcases hx with ⟨rfl,hd⟩ | ⟨hm,hd⟩
    · have h3 := mul_nonneg (show 0 ≤ q*(n-3)-c by linarith) (show 0 ≤ d-2 by linarith)
      simp [TollCase.score,price]; nlinarith
    · have h3 := mul_nonneg (show 0 ≤ q*(n-3)-c by linarith) (show 0 ≤ d-3 by linarith)
      have h4 := mul_nonneg hq (show 0 ≤ n-3-m by linarith)
      simp [TollCase.score,price]; nlinarith
  | oneThen m d =>
    obtain ⟨hm,hd⟩ := hx
    have h3 := mul_nonneg (show 0 ≤ q*(n-3)-c by linarith) (show 0 ≤ d-2 by linarith)
    have h4 := mul_nonneg hq (show 0 ≤ n-3-m by linarith)
    simp [TollCase.score,price]; nlinarith

theorem pay_with_extra (g P q c w : ℤ)
    (hg : 4 ≤ g) (hP : 7 ≤ P) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (slope : c*(P+g-2) ≤ 2*q)
    (hw : w ≤ 2*c-4*q ∨ w ≤ 5*c-q*(3*g-5)) :
    c*(P-g+2)+w+(2*c+2*q) ≤ 0 := by
  rcases hw with hw | hw
  · have h := mul_le_mul_of_nonneg_left (show P-g+6 ≤ P+g-2 by omega) hc
    nlinarith
  · have h := mul_le_mul_of_nonneg_left (show P-g+9 ≤ 2*(P+g-2) by omega) hc
    have hh := mul_le_mul_of_nonneg_left (show 4 ≤ 3*g-7 by omega) hq
    nlinarith

-- The gap list of a real binary run has one more gap than short moves.
-- Its score therefore needs an extra 2*q after using the paired count.
theorem real_run_score (g P q c L K : ℤ)
    (hq : 0 ≤ q) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (slope : c*(P+g-2) ≤ 2*q)
    (h : 2*(L+(K+1)) ≤ (P+g-2)*(K+1)+(P-g+2)) :
    2*c*(L+K)-2*q*K ≤ c*(P-g+2)+2*q := by
  have hu := charged_run c q (P+g-2) (P-g+2) (L+K+1) (K+1)
      hc (by omega) (by convert h using 1 <;> ring) slope
  linarith

-- A truncation allowance of one macro at the far boundary costs at most 2*c.
-- Short mode-four departures cannot be followed by an extra-long mode-four token.
theorem pay_real_run (g P q c w : ℤ)
    (hg : 4 ≤ g) (hP : 8 ≤ P) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (slope : c*(P+g-2) ≤ 2*q)
    (hw : w ≤ 2*c-4*q ∨ w ≤ 5*c-q*(3*g-5)+(2*c+2*q)) :
    c*(P-g+2)+2*q+2*c+w ≤ 0 := by
  rcases hw with hw | hw
  · have h := mul_le_mul_of_nonneg_left (show P-g+6 ≤ P+g-2 by omega) hc
    nlinarith
  · have h := mul_le_mul_of_nonneg_left (show 2*(P-g+11) ≤ 3*(P+g-2) by omega) hc
    have hh := mul_le_mul_of_nonneg_left (show 3 ≤ 3*g-9 by omega) hq
    nlinarith

#print axioms real_run_score
#print axioms pay_real_run
#print axioms other_price
#print axioms pay_with_extra
#print axioms move_cut
#print axioms one_shapes
#print axioms one0
#print axioms one1
#print axioms one2
#print axioms one3
#print axioms one4
#print axioms zero0
#print axioms zero3
#print axioms local_price
#print axioms toll_after_extra

-- Exact cross-products at b=0: certificate ceilings, not new bounds.
theorem benchmark14 : (6827480-1 : ℕ)*2666 < 18202060344 ∧ 18202060344 ≤ 6827480*2666 ∧ 93884313611+6827480 < 93891141157 := by decide +kernel
#print axioms benchmark14
theorem benchmark17 : (11810201393-1 : ℕ)*6422 < 75845113343130 ∧ 75845113343130 ≤ 11810201393*6422 ∧ 377917892352014+11810201393 < 377929702570911 := by decide +kernel
#print axioms benchmark17
theorem benchmark20 : (39947849936821-1 : ℕ)*13142 < 524994643869694524 ∧ 524994643869694524 ≤ 39947849936821*13142 ∧ 2560949482291200017+39947849936821 < 2560989430180292444 := by decide +kernel
#print axioms benchmark20
end Deficit462
