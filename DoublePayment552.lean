import UniformDouble552
namespace DoublePayment552

def packet : List ℕ := List.replicate 5 13 ++ [11]
def Guard (xs : List ℕ) : Prop :=
  ∀ pre post y, xs = pre ++ List.replicate 6 13 ++ y::post → y≤2
def NoDouble (xs : List ℕ) : Prop := ∀ l r, xs ≠ l ++ packet ++ packet ++ r

def carry (paid : Bool) : ℕ := if paid then 6 else 0
def crumb (paid : Bool) : List ℕ := if paid then packet else []

/-- Credit for a currently full run and the preceding tight packet.
The no-double exclusion makes the tight packet pay only once. -/
theorem pay (as : List ℕ) (h : Guard as) (hd : NoDouble as) (xs : List ℕ) :
    ∀ f pre paid, f≤6 → as=pre++crumb paid++List.replicate f 13++xs →
      (∀ x∈xs, x=13 ∨ x≤11) →
      33*xs.sum+12*f+carry paid ≤ 417*xs.length+78 := by
  intro f pre paid hf he hs
  have hg : UniformDouble552.Guard 13 6 as := by
    intro l r y he
    have hy := h l r y he
    omega
  have hdd : UniformDouble552.NoDouble 13 6 as := by
    exact hd
  have hsize : ∀ x∈xs, x=13 ∨ x+2≤13 := by
    intro x hx
    have hh := hs x hx
    omega
  have hf' : as = pre ++ UniformDouble552.crumb 13 6 paid ++ List.replicate f 13 ++ xs := he
  have H := UniformDouble552.pay 13 6 (by decide) (by decide) as hg hdd xs f pre paid hf hf' hsize
  cases paid with
  | false =>
    change (11:ℤ)*(xs.sum:ℤ)+4*(f:ℤ)+0 ≤ 139*(xs.length:ℤ)+24+2 at H
    have Hcast : ((11*xs.sum+4*f:ℕ):ℤ) ≤ ((139*xs.length+26:ℕ):ℤ) := by
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      linarith
    have hnat : 11*xs.sum+4*f ≤ 139*xs.length+26 := by exact_mod_cast Hcast
    simp [carry]
    omega
  | true =>
    change (11:ℤ)*(xs.sum:ℤ)+4*(f:ℤ)+2 ≤ 139*(xs.length:ℤ)+24+2 at H
    have Hcast : ((11*xs.sum+4*f+2:ℕ):ℤ) ≤ ((139*xs.length+26:ℕ):ℤ) := by
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      linarith
    have hnat : 11*xs.sum+4*f+2 ≤ 139*xs.length+26 := by exact_mod_cast Hcast
    simp [carry]
    omega

#print axioms pay
end DoublePayment552
