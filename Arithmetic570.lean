import Arithmetic563
namespace Arithmetic570
open Arithmetic563
def projected (h : Nat) : Nat :=
  let N := 18*h+5
  let n := N-1
  let g := 6*h+1
  let D := (4*h+1)*(14*h+3)
  let e := (D-1)/2+14*h+3
  let C := 2*((6*h+1)*(8*h+3))+1
  let B := C*(D+e-1)-1
  let t := 2*(g*g+g-1)*B-2*C
  let p := (2*g*g+g-1)*B+(2*D+7)*C
  let F := fac (n-1)
  let num := 2*F*t-2*(n-1)*t-4*p
  let den := (n*(n-2)-2)*t-2*n*B
  fac N+fac n+F+N-3+(num+den-1)/den
theorem projection23 : projected 1=27027341914081599813846 := by decide +kernel
theorem projGain23 : projected 1-value 1 true=1224738 := by decide +kernel
theorem projGain41 : projected 2-value 2 true=217646795105958496112287789585 := by decide +kernel
#print axioms projection23
#print axioms projGain41
end Arithmetic570
