import Compare516
namespace NatCeil517
theorem nat_round (a b d : ℕ) (hab : b ≤ a) (hd : 0 < d) :
    (((a-b+d-1)/d : ℕ):ℤ) = ⌈((a:ℚ)-(b:ℚ))/(d:ℚ)⌉ := by
  have he : 1≤a-b+d := by omega
  have hd' : (0:ℤ)<(d:ℤ) := by exact_mod_cast hd
  have hq : ((a:ℚ)-(b:ℚ))/(d:ℚ) = (((a:ℤ)-(b:ℤ):ℤ):ℚ)/(d:ℚ) := by push_cast; rfl
  have hceil := Compare516.ceil_int_div ((a:ℤ)-(b:ℤ)) (d:ℤ) hd'
  rw [hq,show (d:ℚ)=((d:ℤ):ℚ) by norm_cast,hceil,Int.natCast_ediv,
    Nat.cast_sub he,Nat.cast_add,Nat.cast_sub hab]
  norm_num
#print axioms nat_round
end NatCeil517
