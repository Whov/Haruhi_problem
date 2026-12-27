# usage: lean_files.py k cn bn q words.txt outdir
# word file -> compressed base-32 text in Lean files, and the file with the bound
import sys, array, glob, os
from math import factorial as f
k,cn,bn,q=map(int,sys.argv[1:5]);src,out=sys.argv[5:7];P=k-3;mod='GapN%d'%k
W=[]
for l in open(src):
    v=list(map(int,l.split()))
    if len(v)>1: W.append(([c//P for c in v[:-1]],v[-1]))
W.sort()
# the trie in depth-first order: a gap g < 64 goes down, 64 + 2j goes j steps up, 65 + 2l sets a limit
s=[];cur=[]
for w,l in W:
    c=0
    while c<len(cur) and c<len(w) and cur[c]==w[c]: c+=1
    if len(cur)>c: s.append(64+2*(len(cur)-c))
    s+=w[c:]; s.append(65+2*l); cur=w
n=len(s);a=array.array('H',s).tobytes();K=4;H={};i=0;tok=[]
def ext(x,y):  # match length of s[x:] and s[y:], x < y
    l=0;st=64
    while y+l<n:
        c=min(st,n-y-l)
        if a[2*(x+l):2*(x+l+c)]==a[2*(y+l):2*(y+l+c)]: l+=c;st=min(st*2,1<<16)
        elif c==1: return l
        else: st=c//2
    return l
C='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/'
def v(x):
    o=''
    while x>=32:o+=C[32+x%32];x//=32
    return o+C[x]
def cost(x): return max(1,(x.bit_length()+4)//5)
while i<n:
    best=0;bd=0;bg=0
    if i+K<=n:
        for j in reversed(H.get(a[2*i:2*i+2*K],[])):
            l=ext(j,i); g=sum(1+cost(y) for y in s[i:i+min(l,64)])+(l-min(l,64))*3-cost(l)-cost(i-j)
            if l and g>bg: best=l;bd=i-j;bg=g
    if bg>0: tok.append((best,bd));e=i+best
    else: tok.append((0,s[i]));e=i+1
    while i<e:
        if i+K<=n:
            L=H.setdefault(a[2*i:2*i+2*K],[])
            if len(L)>=24: del L[0:12]
            L.append(i)
        i+=1
t=''.join(v(x)+v(y) for x,y in tok)
lines=[t[i:i+200] for i in range(0,len(t),200)];F=4000
os.makedirs(out+'/'+mod,exist_ok=True)
for x in glob.glob(out+'/%s/Words*.lean'%mod): os.remove(x)
nf=(len(lines)+F-1)//F
for fi in range(nf):
    L=lines[fi*F:(fi+1)*F];ch=[L[i:i+80] for i in range(0,len(L),80)]
    o='''/-!
# The gap words of the certificate for S(%d), compressed (part %d of %d)

Every entry is a piece of the text that `GapEval.build` reads: numbers in base 32, then pairs
`(0, symbol)` or `(length, distance)` of a copying scheme. Nothing is assumed about the text; a wrong
one makes the check fail.
-/

namespace %s.Words%d

'''%(k,fi+1,nf,mod,fi+1)
    for i,c in enumerate(ch): o+='def text%d : List String := [\n'%i+',\n'.join('  "%s"'%x for x in c)+']\n\n'
    o+='def text : List String := List.flatten [\n  '+',\n  '.join(', '.join('text%d'%i for i in range(b,min(b+8,len(ch)))) for b in range(0,len(ch),8))+']\n\nend %s.Words%d\n'%(mod,fi+1)
    open(out+'/%s/Words%d.lean'%(mod,fi+1),'w').write(o)
D=q*(k*k-4*k+1)-cn*(k-1);B=f(k)+f(k-1)+f(k-2)+k-3+-(-(2*q*f(k-2)-2*q*(k-2)-bn)//D)
imp='\n'.join('import %s.Words%d'%(mod,i+1) for i in range(nf))
txt=' ++ '.join('Words%d.text'%(i+1) for i in range(nf))
open(out+'/%s.lean'%mod,'w').write(f'''import GapSim
{imp}

/-!
# `S({k}) ≥ {B:,}`

The certificate has slope `{cn} / {q}` and constant `{bn} / {q}`. Compiled code (`native_decide`)
rebuilds it from its gap words and checks it; everything else is proved in the kernel.
-/

namespace {mod}

open SuperpermLowerBounds SuperpermLowerBounds.Tropic SuperpermutationBounds

def params : GapEval.P where
  k := {k}
  cn := {cn}
  bn := {bn}
  q := {q}

theorem run_eq : GapEval.run params ({txt}) = true := by native_decide

theorem conditions : ConditionsC {k} {cn} {bn} {q} :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem bound_eq : boundC {k} {cn} {bn} {q} = {B} := by decide +kernel

theorem covers_length_ge : ∀ w : List (Fin {k}), Covers w → {B} ≤ w.length := by
  have h := Gap.covers_length_ge_of_check (p := params) (by decide) (by decide) (by decide)
    (by decide +kernel) conditions run_eq
  change ∀ w : List (Fin {k}), Covers w → boundC {k} {cn} {bn} {q} ≤ w.length at h
  rwa [bound_eq] at h

end {mod}
''')
print('words',len(W),'symbols',n,'tokens',len(tok),'chars',len(t),'files',nf,'bound',B)
