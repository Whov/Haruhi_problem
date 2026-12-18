import General515
namespace Compare515
open SuperpermLowerBounds General515
-- Integer-scaled transcription of the public residue-two formula in Almanac #65.
def old65 (g : Nat) : Nat :=
  let n := 3*g+2
  let S := (n-1:Nat)
  let r := (Price515.R g : ℤ)
  let P := (g:ℤ)*(2*(g:ℤ)+1)
  let t := (2*((g:ℤ)*(g:ℤ)+(g:ℤ)-1))*r-1
  let f := (S.factorial:ℤ)
  let z := (S:ℤ)
  let u := t*((z-2)*f-2*(z-1))-2*f*r-4*P*r-6
  let v := (z*z-2*z-2)*t-2*z*r
  n+(n+1)*S.factorial-3+((u+v-1)/v).toNat

def newer (g : Nat) : Nat := boundC (3*g+2) (cn g) (bn g) (qn g)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem gains20_50 : (List.range 11).all (fun k => decide (old65 (k+6) < newer (k+6))) = true := by
  decide +kernel

theorem exact35 : newer 11 = 10637080078244120551310711674826395669378 := by decide +kernel
theorem exact38 : newer 12 = 537158939386584705855948469613247484418046152 := by decide +kernel

#print axioms gains20_50
#print axioms exact35
#print axioms exact38
end Compare515
