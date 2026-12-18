import Compare516

namespace Baseline517
theorem factorial_ratio (n : ℕ) (hn : 2 ≤ n) :
    ((n-1).factorial:ℚ)/((n:ℚ)-1)=((n-2).factorial:ℚ) := by
  have h : (n-1).factorial = (n-1)*(n-2).factorial := by
    conv_lhs => rw [show n-1=(n-2)+1 by omega,Nat.factorial_succ]
    rw [show n-2+1=n-1 by omega]
  rw [h,Nat.cast_mul,Nat.cast_sub (by omega : 1≤n)]
  simp only [Nat.cast_one]
  exact mul_div_cancel_left₀ _ (show (n:ℚ)-1≠0 by
    have : (2:ℚ)≤(n:ℚ) := by exact_mod_cast hn
    linarith)

theorem offset_ge3 (n : ℕ) (f H : ℕ) (hn : 3≤n) :
    n+(n+1)*f-3+H=n*f+f+H+n-3 := by
  have hm : (n+1)*f=n*f+f := by ring
  rw [hm]
  omega

#print axioms factorial_ratio
#print axioms offset_ge3
end Baseline517
