import Std
namespace Exact559
/-- Integer normalization of the two ceiling evaluations, independently of
the remaining word-geometry hypotheses. -/
def audited (n f numerator denominator large : Nat) : Prop :=
    (numerator+denominator-1)/denominator + (n+2)*f+n-2 = large

theorem ceiling17 :
    audited 16 20922789888000 1710668224032570094 1296467 377929702570998 := by
  unfold audited
  decide +kernel

theorem ceiling20 :
    audited 19 121645100408832000 6049410843331215243354 939011 2560989430180566447 := by
  unfold audited
  decide +kernel

#print axioms ceiling17
#print axioms ceiling20
end Exact559
