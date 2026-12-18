import Mathlib.Tactic
import Mathlib.Data.List.Rotate
namespace Escape460

def atOffset (p : List α) (a : α) (j : Nat) := p.rotate j ++ [a]

theorem cut (p s : List α) (a : α) :
    atOffset (p ++ s) a p.length = s ++ p ++ [a] := by
  simp [atOffset, List.rotate_append_length_eq]

theorem mode0 (p : List α) (b c z a : α) :
    (atOffset (p ++ [b,c,z]) a p.length).rotate 1 =
      atOffset (z :: p ++ [a,c]) b (p.length + 2) := by
  have h : atOffset (z :: p ++ [a,c]) b (p.length+2) =
      [c] ++ (z :: p ++ [a]) ++ [b] := by
    simpa [List.append_assoc] using cut (z :: p ++ [a]) [c] b
  rw [h, cut]
  simp [List.rotate_cons_succ,List.append_assoc]

theorem mode1 (x : α) (p : List α) (b c z a : α) :
    (atOffset (x :: p ++ [b,c,z]) a (p.length + 3)).rotate 2 =
      atOffset (z :: p ++ [b,c,a]) x 1 := by
  have h : atOffset (x :: p ++ [b,c,z]) a (p.length+3) =
      z :: x :: p ++ [b,c,a] := by
    simpa [List.append_assoc] using cut (x :: p ++ [b,c]) [z] a
  rw [h]
  simp [atOffset,List.rotate_cons_succ,List.append_assoc]

theorem mode2 (p : List α) (b c z a : α) :
    atOffset (p ++ [b,c,z]) a 0 = atOffset (z :: p ++ [b,c]) a 1 := by
  simp [atOffset,List.rotate_cons_succ,List.append_assoc]

theorem mode3 (p : List α) (b c z a : α) :
    (atOffset (p ++ [b,c,z]) a 0).rotate (p.length + 1) =
      atOffset (p ++ [c,z,a]) b p.length := by
  rw [cut]
  simp only [atOffset,List.rotate_zero]
  rw [show (p ++ [b,c,z]) ++ [a] = (p ++ [b]) ++ [c,z,a] by simp [List.append_assoc]]
  rw [show p.length + 1 = (p ++ [b]).length by simp, List.rotate_append_length_eq]
  simp

-- Literal unpacking of the weight-three moves in TropicSound.
def seam (t : Nat) : List α → List α
  | a :: b :: c :: rest =>
    rest ++ (match t with
      | 0 => [a,c,b]
      | 1 => [b,a,c]
      | 2 => [b,c,a]
      | 3 => [c,a,b]
      | _ => [c,b,a])
  | w => w

def move (p : List α) (a : α) (d t : Nat) :=
  seam t (a :: p.rotate (p.length - 1 - d))

theorem deficitTwo_move (p : List α) (b c z a : α) (t : Nat) :
    move (p ++ [b,c,z]) a 2 t = seam t (a :: b :: c :: z :: p) := by
  unfold move
  rw [show (p ++ [b,c,z]).length - 1 - 2 = p.length by simp]
  rw [List.rotate_append_length_eq]
  rfl

theorem zero_move (p : List α) (x z a : α) :
    move (x :: p ++ [z]) a 0 4 = p ++ [x,z,a] := by
  unfold move
  rw [show (x :: p ++ [z]).length - 1 - 0 = (x :: p).length by simp]
  rw [show x :: p ++ [z] = (x :: p) ++ [z] by rfl, List.rotate_append_length_eq]
  simp [seam]

theorem eligible_offsets (n : ℕ) (hn : 8 ≤ n) :
    n-4 < n-1-2 ∧ n-2 < n-1 ∧ 1 < n-1-2 ∧ 0 < n-1-2 := by omega

def price (n q c m d : ℤ) := 2*q*(m+1) - (q*(n-3)-c)*d

theorem deficitTwo_price (n q c m : ℤ) :
    price n q c m 2 = 2*c + 2*q*(m-(n-4)) := by unfold price; ring

theorem escape_pair_price (n q c m j : ℤ)
    (hq : 0 ≤ q) (hm : m ≤ n-3) (hj : j ≤ 0) :
    price n q c m 2 + price n q c j 2 ≤ 4*c - 2*q*(n-5) := by
  rw [deficitTwo_price,deficitTwo_price]
  nlinarith [mul_nonneg hq (show 0 ≤ n-3-m by linarith), mul_nonneg hq (show 0 ≤ -j by linarith)]

theorem can_pay_restart (n q c P : ℤ)
    (hn : 6 ≤ n)
    (hs : c*(P+5) ≤ 2*q) (hq : 0 ≤ q) :
    4*c - 2*q*(n-5) ≤ - c*(P+1) := by
  nlinarith [mul_nonneg hq (show 0 ≤ n-6 by linarith)]

theorem charged_run (c q H B M K : ℤ)
    (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hcount : 2*M ≤ H*K+B) (hslope : c*H ≤ 2*q) :
    2*c*M - 2*q*K ≤ c*B := by
  nlinarith [mul_le_mul_of_nonneg_left hcount hc, mul_le_mul_of_nonneg_right hslope hK]

theorem pair_covers_run (n q c m j H B M K : ℤ)
    (hq : 0 ≤ q) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hm : m ≤ n-3) (hj : j ≤ 0)
    (hcount : 2*M ≤ H*K+B) (hslope : c*H ≤ 2*q)
    (hpay : c*(B+4) ≤ 2*q*(n-5)) :
    2*c*M - 2*q*K + (price n q c m 2 + price n q c j 2) ≤ 0 := by
  have h1 := charged_run c q H B M K hc hK hcount hslope
  have h2 := escape_pair_price n q c m j hq hm hj
  linarith

theorem v459_toll (g P q c : ℤ)
    (hg : 3 ≤ g) (hP : 7 ≤ P) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (slope : c*(P+g-2) ≤ 2*q) :
    c*(P-g+6) ≤ 2*q*(3*g-3) := by
  have hm : 2 ≤ 3*g-3 := by omega
  have h : P-g+6 ≤ 2*(P+g-2) := by omega
  nlinarith [mul_le_mul_of_nonneg_left h hc, mul_le_mul_of_nonneg_left hm hq]

#print axioms v459_toll
#print axioms deficitTwo_move
#print axioms zero_move
#print axioms pair_covers_run
#print axioms mode0
#print axioms mode1
#print axioms mode2
#print axioms mode3
#print axioms escape_pair_price
#print axioms can_pay_restart
end Escape460
