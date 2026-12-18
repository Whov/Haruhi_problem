import Std
namespace Arithmetic563
def fac : Nat → Nat
 | 0 => 1
 | n+1 => (n+1)*fac n

def value (h : Nat) (tight : Bool) : Nat :=
  let N := 18*h+5
  let n := N-1
  let g := 6*h+1
  let D := (4*h+1)*(14*h+3)
  let e := (D-1)/2+14*h+3
  let b := D+e-(if tight then 1 else 0)
  let t := 2*(g*g+g-1)*b-2
  let p := (2*g*g+g-1)*b+2*D+(if tight then 3 else 1)
  let F := fac (n-1)
  let num := 2*F*t-2*(n-1)*t-4*p
  let den := (n*(n-2)-2)*t-2*n*b
  fac N+fac n+F+N-3+(num+den-1)/den

theorem match23 : value 1 true=27027341914081598589108 := by decide +kernel
theorem gain41 : value 2 true-value 2 false=107494731196777599351958093278320 := by decide +kernel
theorem gain59 : value 3 true-value 3 false=3658297489638083145872085657174605413296896119751516302696585 := by decide +kernel
#print axioms match23
#print axioms gain41
#print axioms gain59
end Arithmetic563
