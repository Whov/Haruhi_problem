import sys
from math import factorial as f
txt,out,k,cn,bn,q,loose,mod=sys.argv[1:9];k,cn,bn,q=map(int,(k,cn,bn,q))
s=open(txt).read().strip()
P=q*(k*k-4*k+1)-cn*(k-1);B=f(k)+f(k-1)+f(k-2)+k-3+-(-(2*q*f(k-2)-2*q*(k-2)-bn)//P)
C=200
lines=[s[i:i+C] for i in range(0,len(s),C)]
chunks=[lines[i:i+80] for i in range(0,len(lines),80)]
o='''/-!
# The forbidden words of the certificate for S(%d), compressed

Every entry is a piece of the text that `TropicEval.build` reads: numbers in base 32, then pairs
`(0, symbol)` or `(length, distance)` of a copying scheme. Nothing is assumed about the text; a wrong
one makes the check fail.
-/

namespace %s

'''%(k,mod)
for i,c in enumerate(chunks):
    o+='def text%d : List String := [\n'%i+',\n'.join('  "%s"'%x for x in c)+']\n\n'
o+='def text : List String := List.flatten [\n  '+',\n  '.join(', '.join('text%d'%i for i in range(a,min(a+8,len(chunks)))) for a in range(0,len(chunks),8))+']\n\nend %s\n'%mod
open(out+'/%sWords.lean'%mod,'w').write(o)
print('bound',B,'lines',o.count('\n'))
open(out+'/%s.lean'%mod,'w').write(f'''import LowerBounds.TropicNative
import {mod}Words

/-!
# `S({k}) ≥ {B:,}`

The certificate has slope `{cn} / {q}` and constant `{bn} / {q}`. Compiled code (`native_decide`)
rebuilds it from its forbidden words and checks it; everything else is proved in the kernel.
-/

namespace {mod}

open SuperpermLowerBounds SuperpermLowerBounds.Tropic SuperpermutationBounds

def params : TropicEval.Params where
  k := {k}
  Dt := 3
  cn := {cn}
  bn := {bn}
  q := {q}
  bias := {2**40}

theorem run_eq : TropicEval.run params {loose} 100000 text = true := by native_decide

theorem conditions : ConditionsC {k} {cn} {bn} {q} :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem bound_eq : boundC {k} {cn} {bn} {q} = {B} := by decide +kernel

theorem covers_length_ge : ∀ w : List (Fin {k}), Covers w → {B} ≤ w.length := by
  have h := Native.covers_length_ge_of_checkAll (p := params) run_eq conditions
  change ∀ w : List (Fin {k}), Covers w → boundC {k} {cn} {bn} {q} ≤ w.length at h
  rwa [bound_eq] at h

end {mod}
''')
