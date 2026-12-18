import Compare516
namespace NoTrunc517
theorem threshold (n : ℕ) (hn : 50≤n) :
    2*(n-2)+(8*n-14)≤2*(n-2).factorial := by
  have h1 : 10*n≤n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : n^2≤n^13 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 := Compare516.factorialGrowth n hn
  omega

theorem scaled (n q : ℕ) (hn : 50≤n) :
    2*q*(n-2)+q*(8*n-14)≤2*q*(n-2).factorial := by
  have h := Nat.mul_le_mul_left q (threshold n hn)
  rw [show 2*q*(n-2)+q*(8*n-14)=q*(2*(n-2)+(8*n-14)) by ring, show 2*q*(n-2).factorial=q*(2*(n-2).factorial) by ring]
  exact h

#print axioms scaled
end NoTrunc517
