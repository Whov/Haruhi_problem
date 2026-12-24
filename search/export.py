#!/usr/bin/env python3
"""Turn a solver dump into a TropicCert (Djokovic's Lean format), re-checking every CertValid condition here."""
import sys,os
from math import factorial as fac
from collections import defaultdict
dump,outdir,name=sys.argv[1:4]
L=open(dump).read().split('\n');k,D,q,cn=map(int,L[0].split());NA=int(L[1]);al=[tuple(map(int,x.split())) for x in L[2:2+NA]]
V=int(L[2+NA]);par=[];sym=[];dead=[];psi=[];cond=[]
for x in L[3+NA:3+NA+V]:
    p=x.split();par.append(int(p[0]));sym.append(int(p[1]));dead.append(p[2]=='1');psi.append([None if z=='x' else int(z) for z in p[3:6]]);c=list(map(int,p[7:]));cond.append(list(zip(c[::2],c[1::2])))
A=q*(k-3)-cn
w=[2*q*(m+1)-A*d for m,d,t in al]
def nextF(f,m,d):
    if f==1 and (m>=1 or d==0): return None
    fm=0 if m>=1 else f
    if d==0: return 0
    if d==1: return 2 if fm==2 else 1
    return 2
NF=[[nextF(f,m,d) for m,d,t in al] for f in range(3)]
# ---------- geometry, straightforward list version
def w3(y,t):
    a,b,c=y[0],y[1],y[2];return y[3:]+list([(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)][t])
def adv(u,r): x=u[:-1];return x[r:]+x[:r]+u[-1:]
def canon(u): i=u.index(1);return tuple(u[i:]+u[:i])
def nxt(u,d,t):
    e=adv(u,k-2-d);return w3([e[-1]]+e[:-1],t)
def expand(word):
    o=[]
    for a in word:
        m,d,t=al[a];o+= [(0,4)]*m+[(d,t)]
    return o
def witness(word):
    """collision between a block of the first letter and a block of the last letter (or the entry block after it)"""
    s=expand(word);n0=al[word[0]][0]+1;n1=len(s)-al[word[-1]][0]-1;u=list(range(1,k+1));seen={}
    for i,(d,t) in enumerate(s):
        if i<n0:
            for r in range(k-1-d): seen[canon(adv(u,r))]=(i,r)
        if i>=max(n1,n0):
            for r in range(k-1-d):
                c=canon(adv(u,r))
                if c in seen: return seen[c]+(i,r)
        u=nxt(u,d,t)
    c=canon(u)
    if c in seen: return seen[c]+(len(s),0)
    return None
forb2=[[0]*NA for _ in range(NA)]
for s in range(NA):
    st=expand([s]);u=list(range(1,k+1));S0=set()
    for d,t in st:
        for r in range(k-1-d): S0.add(canon(adv(u,r)))
        u=nxt(u,d,t)
    assert canon(u) not in S0
    for a in range(NA):
        S=set(S0);v=u;ok=False
        for d,t in expand([a]):
            for r in range(k-1-d):
                c=canon(adv(v,r))
                if c in S: ok=True;break
                S.add(c)
            if ok:break
            v=nxt(v,d,t)
        forb2[s][a]=1 if ok or canon(v) in S else 0
# ---------- automaton rebuilt from the trie
ch=[{} for _ in range(V)]
for u in range(1,V): ch[par[u]][sym[u]]=u
fail=[0]*V;steps=[0]*V;condfrom=[[] for _ in range(V)]
def goto(u,a):  # returns (v,number of fail hops from u to the parent of v)
    h=0
    while True:
        if a in ch[u]: return ch[u][a],h
        if u==0: return 0,h
        u=fail[u];h+=1
for u in range(1,V):
    if par[u]:
        v,h=goto(fail[par[u]],sym[u]);fail[u]=v;steps[u]=h+1
    assert fail[u]<u
    if dead[fail[u]] and not dead[u]: dead[u]=True
def pref(u):
    o=[]
    while u: o.append(sym[u]);u=par[u]
    return o[::-1]
def deadcond(u,a):
    m,d,t=al[a]
    while u:
        for p,dm in cond[u]:
            if m>p or (m==p and d<=dm): return u
        u=fail[u]
    return None
maxpsi=[[None]*3 for _ in range(NA)]
for u in range(1,V):
    if dead[u]: continue
    for f in range(3):
        if psi[u][f] is not None and (maxpsi[sym[u]][f] is None or psi[u][f]>maxpsi[sym[u]][f]): maxpsi[sym[u]][f]=psi[u][f]
def le(src,a,v):
    for f in range(3):
        nf=NF[f][a]
        if nf is None or src[f] is None: continue
        if psi[v][nf] is None or src[f]+w[a]>psi[v][nf]: return False
    return True
d1=[ch[0][a] for a in range(NA)]
O=[[a for a in range(NA) if not forb2[s][a] and not le(maxpsi[s],a,d1[a])] for s in range(NA)]
print('overridden pairs',{al[s]:[al[a] for a in O[s]] for s in range(NA) if O[s]})
# ---------- states actually needed
need=[False]*V;need[0]=True;stack=[0]
def add(u):
    while not need[u]: need[u]=True;stack.append(u);u=par[u]
for a in range(NA): add(d1[a])
trans={};fidx={};forbs=[]
while stack:
    u=stack.pop()
    if u==0: continue
    if fail[u]: add(fail[u])
    if psi[u]==[None]*3: pass
    for a in O[sym[u]]:
        g=deadcond(u,a)
        if g is not None: key=(g,a)
        else:
            v,h=goto(u,a)
            assert v
            if dead[v]:
                z=v
                while dead[fail[z]]: z=fail[z]
                key=(z,-1)
            else:
                add(v);trans[(u,a)]=('alive',v,h);continue
        if key not in fidx: fidx[key]=len(forbs);forbs.append(pref(key[0])+([a] if key[1]>=0 else []))
        trans[(u,a)]=('dead',fidx[key])
ids=[u for u in range(V) if need[u]];nw={u:i for i,u in enumerate(ids)}
assert not any(dead[u] for u in ids)
print('states',len(ids),'of',V,'forbidden words',len(forbs),'longest',max(map(len,forbs)),'total',sum(map(len,forbs)))
# ---------- check every condition with exact integers
bn=0
root_ok=psi[0][1] is not None and psi[0][1]>=0;assert root_ok
for a in range(NA): assert le(psi[0],a,d1[a])
for u in ids:
    s=sym[u];d0=u>0 and al[s][1]==0
    for f in range(3):
        p=psi[u][f]
        if p is None: continue
        rr=1 if f==1 or d0 else k-2
        assert p+2*q*rr-A*(D+1)<=psi[0][2],('reset',u,f)
        bn=max(bn,p+2*q+2*q*(k-4)-(1 if f==2 else 2)*A)
        if not(f==1 or d0): bn=max(bn,p+2*q*(k-2)+2*q*(k-4)-2*A)
    if u:
        for a in O[s]:
            t=trans[(u,a)]
            if t[0]=='alive': assert le(psi[u],a,t[1])
wit=[]
for wd in forbs:
    x=witness(wd);assert x is not None,'no collision';wit.append(x)
def hpv(n): return fac(n)+fac(n-1)+fac(n-2)+n-3
Pi=q*(k*k-4*k+1)-cn*(k-1)
bound=hpv(k)+(2*q*fac(k-2)-(2*q*(k-2)+bn)+Pi-1)//Pi
assert bn+cn*k<=q*k*(k-5) and bn+4*cn+2*q*k<=4*q*(k-3)+(q*(k-5)-cn)*(k-2) and 2*q*(k-2)+bn+cn*(k-1)<=q*(k*k-4*k+1)
print('ALL CHECKS PASS k=%d cn=%d bn=%d q=%d bound=%d'%(k,cn,bn,q,bound))
if outdir=='-': sys.exit()
# ---------- Lean output
os.makedirs(outdir+'/'+name,exist_ok=True);NS='SuperpermLowerBounds.Tropic.'+name
W=lambda f,s:open(f'{outdir}/{name}/{f}.lean','w').write(s)
HEAD=lambda imp:''.join(f'import {i}\n' for i in imp)+f'\nnamespace {NS}\nopen SuperpermLowerBounds.Tropic\nlocal notation "sel(" c ", " a ", " b ")" => @Bool.rec (fun _ => _) b a c\n\n'
END=f'\nend {NS}\n'
def tree(nm,lo,hi,var):
    if hi-lo==1: return f'{nm}{lo}'
    m=(lo+hi)//2;return f'sel(Nat.ble {m} {var}, {tree(nm,m,hi,var)}, {tree(nm,lo,m,var)})'
def packed(nm,vals,bits,per):
    out=[];n=max(1,(len(vals)+per-1)//per)
    for c in range(n):
        x=0
        for i,v in enumerate(vals[c*per:(c+1)*per]):
            assert 0<=v<1<<bits,(nm,v);x|=v<<(bits*i)
        out.append(f'private noncomputable def {nm}_c{c} : Nat := {hex(x)}\n')
    out.append(f'private noncomputable def {nm}_chk (c : Nat) : Nat := {tree(nm+"_c",0,n,"c")}\n')
    out.append(f'noncomputable def get_{nm} (i : Nat) : Nat := Nat.mod (Nat.div ({nm}_chk (Nat.div i {per})) (Nat.pow {1<<bits} (Nat.mod i {per}))) {1<<bits}\n\n')
    return ''.join(out)
bias=-min(p for u in ids for p in psi[u] if p is not None)
enc=lambda p:0 if p is None else p+bias+1
SB=20;N=len(ids)
symid=[0]*((k-2)*(D+1)*5)
for a,(m,d,t) in enumerate(al): symid[(m*(D+1)+d)*5+t]=a+1
mode=[1 if forb2[s][a] else (2 if a in O[s] else 0) for s in range(NA) for a in range(NA)]
def ovl(l):
    e='[]'
    for s in reversed([s for s in range(NA) if O[s]]): e=f'sel(Nat.beq s {s}, [{", ".join(map(str,O[s]))}], {e})'
    return e
W('DataAlpha',HEAD(['LowerBounds.TropicSound'])+packed('symInfo',[m+16*d+256*t for m,d,t in al],12,NA)+packed('symId',symid,12,len(symid))
  +packed('d1State',[nw[x] for x in d1],SB,NA)+''.join(packed(f'maxPsi{f}',[enc(maxpsi[s][f]) for s in range(NA)],32,NA) for f in range(3))
  +packed('pairMode',mode,2,4096)+f'noncomputable def get_ovList (s : Nat) : List Nat := {ovl(O)}\n'+END)
LB=16
W('DataCegar',HEAD(['LowerBounds.TropicFast'])
  +''.join(f'private noncomputable def cw_{i} : Nat := {hex(sum(a<<(8*j) for j,a in enumerate(x)))}\n' for i,x in enumerate(forbs))
  +packed('cegarLen',[len(x) for x in forbs],LB,256)
  +f'noncomputable def cegarPacked (fid : Nat) : Nat := {tree("cw_",0,len(forbs),"fid")}\nnoncomputable def get_cegarForb (fid : Nat) : List Nat := unpack (get_cegarLen fid) (cegarPacked fid)\n'
  +packed('cegarWit',[i1+(j1<<20)+(i2<<24)+(j2<<44) for i1,j1,i2,j2 in wit],48,256)+END)
def ob(f):return packed(*f)
stv=[0]+ids[1:]
W('DataStates',HEAD(['LowerBounds.TropicSound'])+packed('stD0',[1 if u and al[sym[u]][1]==0 else 0 for u in ids],1,4096)
  +packed('stPar',[nw[par[u]] if u else 0 for u in ids],SB,512)+packed('stSym',[sym[u] for u in ids],8,1024)
  +packed('stFail',[nw[fail[u]] for u in ids],SB,512)+packed('stFailSteps',[steps[u] for u in ids],12,1024)
  +''.join(packed(f'stPsi{f}',[enc(psi[u][f]) for u in ids],32,256) for f in range(3))+END)
EB=40;mo=max(len(x) for x in O);PB=4+EB*mo
def ov(u):
    if u==0: return 0
    x=len(O[sym[u]])
    for i,a in enumerate(O[sym[u]]):
        t=trans[(u,a)]
        e=a+(512*t[1]+256 if t[0]=='dead' else 512*nw[t[1]]+(t[2]<<(9+SB)))
        assert e<1<<EB;x|=e<<(4+EB*i)
    return x
W('DataOv',HEAD(['LowerBounds.TropicSound'])+packed('ovPack',[ov(u) for u in ids],PB,128)
  +f'''noncomputable def decodeOvEntries : Nat → Nat → List (Nat × EdgeRes)
  | 0, _ => []
  | n + 1, x =>
    let e := Nat.mod x {1<<EB}
    let a := Nat.mod e 256
    let isDead := Nat.mod (Nat.div e 256) 2
    let val := Nat.mod (Nat.div e 512) {1<<SB}
    let steps := Nat.div e {1<<(9+SB)}
    let res := sel(Nat.beq isDead 1, EdgeRes.dead val, EdgeRes.alive val steps)
    (a, res) :: decodeOvEntries n (Nat.div x {1<<EB})

noncomputable def get_ovMap (u : Nat) : List (Nat × EdgeRes) :=
  let x := get_ovPack u
  decodeOvEntries (Nat.mod x 16) (Nat.div x 16)
'''+END)
W('Data',''.join(f'import LowerBounds.{name}.{x}\n' for x in ('DataAlpha','DataCegar','DataStates','DataOv'))+f'''
namespace {NS}
open SuperpermLowerBounds.Tropic
local notation "sel(" c ", " a ", " b ")" => @Bool.rec (fun _ => _) b a c

private noncomputable def decOpt (v : Nat) : Option Nat :=
  sel(Nat.beq v 0, none, some (Nat.sub v 1))

noncomputable def cert : TropicCert where
  k := {k}
  D_track := {D}
  cn := {cn}
  bn := {bn}
  q := {q}
  A := {A}
  bias := {bias}
  ALPHA := {NA}
  V := {N}
  numCegar := {len(forbs)}
  symInfo := fun a =>
    let v := get_symInfo a
    (Nat.mod v 16, Nat.mod (Nat.div v 16) 16, Nat.div v 256)
  symId := fun m d t => decOpt (get_symId ((m * {D+1} + d) * 5 + t))
  d1State := get_d1State
  stD0 := fun u => Nat.beq (get_stD0 u) 1
  stPsi := fun u f =>
    sel(Nat.beq f 0, decOpt (get_stPsi0 u), sel(Nat.beq f 1, decOpt (get_stPsi1 u), decOpt (get_stPsi2 u)))
  stPar := get_stPar
  stSym := get_stSym
  stFail := get_stFail
  stFailSteps := get_stFailSteps
  maxPsi := fun s f =>
    sel(Nat.beq f 0, decOpt (get_maxPsi0 s), sel(Nat.beq f 1, decOpt (get_maxPsi1 s), decOpt (get_maxPsi2 s)))
  cegarForb := get_cegarForb
  cegarWit := fun fid =>
    let v := get_cegarWit fid
    (Nat.mod v 1048576, Nat.mod (Nat.div v 1048576) 16, Nat.mod (Nat.div v 16777216) 1048576, Nat.div v 17592186044416)
  pairMode := fun s a => get_pairMode (s * {NA} + a)
  ovList := get_ovList
  ovMap := get_ovMap

/-- The shallow witness check of `LowerBounds.TropicFast` for the forbidden word `fid`. -/
noncomputable def checkCegar (cert : TropicCert) (fid : Nat) : Bool :=
  force (cegarPacked fid) fun x =>
    fastWitness cert.k (fun i => cert.symInfo (x / 256 ^ i % 256)) (get_cegarLen fid) (cert.cegarWit fid)

theorem cegar_of_check {{fid : Nat}} (h : checkCegar cert fid = true) :
    checkWitness cert.k (expandWord cert.symInfo (cert.cegarForb fid)) (cert.cegarWit fid) = true := by
  rw [checkCegar, force_eq] at h
  exact checkWitness_of_packed h
'''+END)
chk=[]
def C(fn,body): W(fn,f'import LowerBounds.{name}.Data\n\nnamespace {NS}\nopen SuperpermLowerBounds.Tropic\n\n{body}'+END);chk.append(fn)
C('CheckBasic',f'''theorem chk_base : baseCheck cert.k = true := by decide +kernel

theorem chk_alpha : checkRangeAux 0 (fun m => checkRangeAux 0 (fun d => checkRangeAux 0 (fun t => alphaTripleCheck cert m d t) 5) {D+1}) {k-2} = true := by decide +kernel

theorem chk_d1 : checkRangeChunked 0 {NA} (d1Check cert) = true := by decide +kernel

theorem chk_root : checkRangeChunked 0 {NA} (rootEdgeCheck cert) = true := by decide +kernel

theorem chk_pairs : checkRangeChunked 0 {NA} (fun s => checkRangeChunked 0 {NA} (pairDepth1Check cert s)) = true := by decide +kernel
''')
def shard(tag,cuts,body):
    for i in range(len(cuts)-1): C(f'Check{tag}_{i}',body(i,cuts[i],cuts[i+1]-cuts[i]))
oc=list(range(0,N,1024))+[N]
shard('States',oc,lambda i,lo,n:f'theorem chk_states_{i} : checkRangeChunked {lo} {n} (stateCheck cert) = true := by decide +kernel\n')
shard('Over',oc,lambda i,lo,n:f'theorem chk_over_{i} : checkRangeChunked {lo} {n} (checkOverridesState cert) = true := by decide +kernel\n')
cc=[0];acc=0;tot=sum(x[2]+200 for x in wit);T=max(tot/12,1)
for i,x in enumerate(wit):
    acc+=x[2]+200
    if acc>=T and i+1<len(wit): cc.append(i+1);acc=0
cc.append(len(wit))
shard('Cegar',cc,lambda i,lo,n:f'theorem chk_cegar_{i} : checkRangeAux {lo} (checkCegar cert) {n} = true := by decide +kernel\n')
fc=list(range(0,NA,24))+[NA]
shard('Forb2',fc,lambda i,lo,n:f'theorem chk_forb2_{i} : checkRangeAux {lo} (checkForb2Sym cert) {n} = true := by decide +kernel\n')
def ite(cuts,var,spec,thm):
    def go(lo,hi,dep):
        if hi-lo==1: return f'{spec} {thm}_{lo} {var} (by omega) (by dsimp only [cert] at *; omega)'
        m=(lo+hi)//2;pad='    '+' '*dep
        return f'if h{dep} : {var} < {cuts[m]} then\n{pad} {go(lo,m,dep+1)}\n{pad}else\n{pad} {go(m,hi,dep+1)}'
    return '    '+go(0,len(cuts)-1,0)
main='import LowerBounds.TropicSound\nimport LowerBounds.TropicFast\nimport LowerBounds.%s.Data\n'%name+''.join(f'import LowerBounds.{name}.{x}\n' for x in chk)+f'''
namespace {NS}
open SuperpermLowerBounds SuperpermLowerBounds.Tropic SuperpermutationBounds

theorem conditionsC_cert : ConditionsC {k} {cn} {bn} {q} :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem boundC_cert : boundC {k} {cn} {bn} {q} = {bound} := by decide +kernel

theorem certValid : CertValid cert where
  hk5 := by decide +kernel
  hk15 := by decide +kernel
  hD1 := by decide +kernel
  hq := by decide +kernel
  hcn := by decide +kernel
  hA := by decide +kernel
  hV := by decide +kernel
  hbase := chk_base
  halpha := fun m hm d hd t ht =>
    checkRangeAux_spec (checkRangeAux_spec (checkRangeAux_spec chk_alpha m (Nat.zero_le _) (by dsimp only [cert] at *; omega)) d (Nat.zero_le _) (by dsimp only [cert] at *; omega)) t (Nat.zero_le _) (by omega)
  hd1 := fun a ha => checkRangeChunked_spec chk_d1 a (Nat.zero_le _) (by dsimp only [cert] at *; omega)
  hcegar := fun fid hfid => cegar_of_check (
{ite(cc,'fid','checkRangeAux_spec','chk_cegar')}
    )
  hforb2 := fun s hs a ha hpm =>
    forb2_of_checkForb2Sym (
{ite(fc,'s','checkRangeAux_spec','chk_forb2')}
    ) a ha hpm
  hstates := fun u hu =>
{ite(oc,'u','checkRangeChunked_spec','chk_states')}
  hroot := fun a ha => checkRangeChunked_spec chk_root a (Nat.zero_le _) (by dsimp only [cert] at *; omega)
  hpairs := fun s hs a ha =>
    checkRangeChunked_spec (checkRangeChunked_spec chk_pairs s (Nat.zero_le _) (by dsimp only [cert] at *; omega)) a (Nat.zero_le _) (by dsimp only [cert] at *; omega)
  hover := fun u hu =>
{ite(oc,'u','checkRangeChunked_spec','chk_over')}

/-- `S({k}) ≥ {bound}`, by a collision-automaton certificate and Theorem C. -/
theorem covers_length_ge_{bound} : ∀ w : List (Fin {k}), Covers w → {bound} ≤ w.length := by
  have h := covers_length_ge_boundC_of_tropic certValid conditionsC_cert
  change ∀ w : List (Fin cert.k), Covers w → boundC cert.k cert.cn cert.bn cert.q ≤ w.length at h
  simpa [cert, boundC_cert] using h

end {NS}

#print axioms {NS}.covers_length_ge_{bound}
'''
open(f'{outdir}/{name}.lean','w').write(main)
print('wrote',outdir,name,'shards',len(chk))
