import sys,os,array
cert,out,NAME=sys.argv[1:4]; os.makedirs(out,exist_ok=True)
SC=int(os.environ.get("SC","64")); LIM=int(os.environ.get("LIM","0")); NF=int(os.environ.get("NF","64")); NK=int(os.environ.get("NK","64"))
f=open(cert); L=lambda: list(map(int,f.readline().split()))
k,cn,bn,q,RL,nW=L(); root=L()
def pack(l): return int.from_bytes(b''.join([x.to_bytes(5,'little') for x in l]),'little')
def t4(l): return "(.l %s)"%l[0] if len(l)==1 else "(.n "+" ".join(t4(l[r::4]) for r in range(4))+")"
def pad4(l,z):
    n=1
    while n<len(l): n*=4
    return l+[z]*(n-len(l))
def bt(l): return "(.l %s)"%l[0] if len(l)==1 else "(.n %s %s)"%(bt(l[0::2]),bt(l[1::2]))
def pad(l,z):
    n=1
    while n<len(l): n*=2
    return l+[z]*(n-len(l))
ns="namespace SuperpermLowerBounds.Tropic.GapA.%s\n"%NAME
end="\nend SuperpermLowerBounds.Tropic.GapA.%s\n"%NAME
P=k-3
def step(v,d):
    r=k-2-d; p=v[:-1]; p=p[r:]+p[:r]; x=p+[v[-1]]; x=x[k-1:]+x[:k-1]; a,b,c=x[:3]; return x[3:]+[c,b,a]
def stream(v,n):
    for i in range(n): v=step(v,2 if i%P==0 else 0)
    return v
idv=list(range(1,k+1)); pl=lambda c: P*c+k-4 if c<32 else P*(c-32)+k-5
GT=[stream(idv,pl(g)) for g in range(64)]; LT=[stream(idv,l) for l in range(RL+1)]
from operator import itemgetter
GI=[itemgetter(*[x-1 for x in s]) for s in GT]; LI=[itemgetter(*[x-1 for x in s]) for s in LT]
def rot(c): i=c.index(k); return tuple(c[i+1:]+c[:i+1])
def adv(v,j): p=v[:-1]; return p[j:]+p[:j]+v[-1:]
first={}
for i1 in range(P):
    for j1 in range(k-1-(2 if i1==0 else 0)): first[rot(adv(LT[i1],j1))]=(i1,j1)
J=1024; I=nW; J3=3*J; J3I=3*J*I
leaves=[]; bh=[];bc=[];bv=[];bq=[];be=[]
n=LIM or nW
nT=(n+SC-1)//SC; per=(nT+NK-1)//NK
co=oo=None; stats=[0,0,0]
hdr=f"import {NAME}.Dat\n\n/-! Generated. %s -/\n\n"+ns
prevC=[];prevS=[tuple(idv)]
ck=[];ow=[]
def flushT(b,i0,i1):
    global co,oo
    if b%per==0:
        if co: closef(b)
        co=open(f"{out}/Chk{b//per}.lean","w"); co.write(hdr%"The stretches of the words, as numbers (see `dec`).")
        oo=open(f"{out}/Own{b//per}.lean","w"); oo.write(hdr%"The collisions at the ends of the words.")
    co.write(f"\ntheorem w{b} : ∀ i, {i0} ≤ i → i < {i1} → ∃ l, wordB params dat i l = true :=\n  wordsF_spec (p := params) (by decide) {J} {I} (ls := [\n    "+",\n    ".join(ck)+"]) (by decide +kernel)\n")
    oo.write(f"\ntheorem o{b} : ∀ i, {i0} ≤ i → i < {i1} →\n    LimOk {k} (dat.word i (dat.len i)) (dat.lim i (dat.len i)) :=\n  ownsB_spec (by norm_num) (by norm_num) tabs (ls := ["+",".join(ow)+"]) (by decide +kernel)\n")
def comb(o,name,typ,rs,nm):
    # rs: list of (index, lo, hi)
    def rec(a,b,ind):
        if b-a==1: return ind+f"exact {nm}{rs[a][0]} i (by omega) (by omega)\n"
        m=(a+b)//2
        return ind+f"rcases Nat.lt_or_ge i {rs[m][1]} with h{a}_{b} | h{a}_{b}\n"+ind+"· "+rec(a,m,ind+"  ").lstrip()+ind+"· "+rec(m,b,ind+"  ").lstrip()
    o.write(f"\ntheorem {name} : ∀ i, {rs[0][1]} ≤ i → i < {rs[-1][2]} → {typ} := by\n  intro i h h'\n"+rec(0,len(rs),"  "))
TW="∃ l, wordB params dat i l = true"; TO=f"LimOk {k} (dat.word i (dat.len i)) (dat.lim i (dat.len i))"
def closef(b):
    a=(b-1)//per; rs=[(t,t*SC,min(n,(t+1)*SC)) for t in range(a*per,b)]
    comb(co,f"W{a}",TW,rs,"w"); co.write(end); co.close()
    comb(oo,f"O{a}",TO,rs,"o"); oo.write(end); oo.close()
T=0
for i in range(nW):
    st,ln=L(); C=L(); V=L(); S=L(); M=L(); w=f.readline().split(); Pp=L()
    assert max(C)<64 and ln<1024
    bh+=[st+1024*ln,len(bc)+2**20*len(bv)]; bc+=C; bv+=V; bq+=[s*256+m for s,m in zip(S,M)]; be+=[x//32 for x in C[st:]]+[0]; assert len(be)==len(bv)
    if i%8==7 or i==nW-1:
        pass
        leaves.append("⟨0x%x,0x%x,0x%x,0x%x,0x%x⟩"%(pack(bh),pack(bc),pack(bv),pack(bq),pack(be))); bh=[];bc=[];bv=[];bq=[];be=[]
    if i>=n: continue
    x=1; pcs=[]
    for _ in range(Pp[0]):
        m,fi,fj,via,nt=Pp[x:x+5]; x+=5; e=[]
        for _ in range(nt): e.append(3*(Pp[x+2]+J*(Pp[x+1]+I*Pp[x]))); x+=3
        pcs.append((e[::-1],(2 if via else 1)+3*(fj+J*(fi+I*m)))); stats[0]+=nt; stats[1]+=1; stats[2]+=via
    fl=[]
    for e,h in reversed(pcs): fl+=e; fl.append(h)
    ck.append("0x%x"%pack([len(fl)]+fl))
    # collision
    c=0; mc=min(len(prevC),len(C))
    while c<mc and prevC[c]==C[c]: c+=1
    prevS=prevS[:c+1]; v=prevS[-1]
    for g in C[c:]: v=GI[g](v); prevS.append(v)
    prevC=C; l=M[-1]; v=LI[l](v); r=None
    for j2 in range(k-1-(2 if l%P==0 else 0)):
        z=first.get(rot(adv(v,j2)))
        if z and z[0]<pl(C[0]): r=(z[0],z[1],j2); break
    if r is None: print("no witness",i,l,C[:5]); r=(0,0,0)
    ow.append("⟨%d,%d,%d⟩"%r)
    if len(ck)==SC or i==n-1:
        flushT(T,i-len(ck)+1,i+1); T+=1; ck=[]; ow=[]
closef(T); nF=(T-1)//per+1
print("targets,stretches,via",stats,"theorems",T,"files",nF,"leaves",len(leaves),file=sys.stderr)
lv=pad4(leaves,"⟨0,0,0,0,0⟩")
for r in range(NF):
    with open(f"{out}/Data{r}.lean","w") as o:
        o.write("import GapTab2\n\n/-! Generated. The packed words, potentials and scores. -/\n\n"+ns+f"\nset_option maxRecDepth 100000\n\nnoncomputable def t{r} : T4 Lf2 := {t4(lv[r::NF]).replace(" (.l","\n(.l").replace(",0x",",\n0x")}\n"+end)
def lst(l): return "["+",".join(map(str,l))+"]"
sh=lambda s:[4*(k-x) for x in s]
with open(f"{out}/Dat.lean","w") as o:
    o.write("".join(f"import {NAME}.Data{i}\n" for i in range(NF))+"\n/-! Generated. The certificate and the tables. -/\n\n"+ns+"\nopen GapEval\n")
    o.write(f"\ndef params : P where\n  k := {k}\n  cn := {cn}\n  bn := {bn}\n  q := {q}\n")
    def top(l): return l[0] if len(l)==1 else "(.n "+" ".join(top(l[r::4]) for r in range(4))+")"
    o.write(f'''
noncomputable def tt : T4 Lf2 := {top([f"t{r}" for r in range(NF)])}

noncomputable def dat : Dat := datOf2 {nW} {RL} tt

def gtT : Tr (List Nat) := {bt(pad([lst(sh(s)) for s in GT],'[]'))}
def ltT : Tr (List Nat) := {bt(pad([lst(sh(s)) for s in LT],'[]'))}

theorem gt_ok : ∀ g < 64, IsTab {k} (stream {k} (pl {k} g)) (gtT.get g) := by
  have key : ∀ g < 64, tabB {k} (stream {k} (pl {k} g))
      (((gtT.get g).map fun s => {k} - s / 4)) (gtT.get g) = true := by decide +kernel
  exact fun g hg => tabB_spec (by norm_num) (by norm_num) (key g hg)

theorem lt_ok : ∀ l < {RL+1}, IsTab {k} (stream {k} l) (ltT.get l) := by
  have key : ∀ l < {RL+1}, tabB {k} (stream {k} l) ((ltT.get l).map fun s => {k} - s / 4) (ltT.get l) = true := by
    decide +kernel
  exact fun l hl => tabB_spec (by norm_num) (by norm_num) (key l hl)

noncomputable def tabs : Tabs {k} := ⟨64, {RL+1}, gtT.get, ltT.get, gt_ok, lt_ok⟩
'''+end)
with open(f"{out}/All.lean","w") as o:
    o.write("".join(f"import {NAME}.Chk{i}\nimport {NAME}.Own{i}\n" for i in range(nF))+"\n/-! Generated. All facts of the certificate. -/\n\n"+ns)
    rs=[(a,a*per*SC,min(n,(a+1)*per*SC)) for a in range(nF)]
    comb(o,"words_ok'",TW,rs,"W"); comb(o,"own_ok'",TO,rs,"O")
    m=root[0]; ed=[tuple(root[1+3*i:4+3*i]) for i in range(m)]
    v=LT[RL]; r=None
    for j2 in range(k-1-(2 if RL%P==0 else 0)):
        z=first.get(rot(adv(v,j2)))
        if z: r=(z[0],z[1],j2)
    print("root witness",r,ed,file=sys.stderr)
    o.write(f'''
theorem words_ok : ∀ i < {nW}, {TW} := fun i h => words_ok' i (Nat.zero_le i) h

theorem own_ok : ∀ i < {nW}, {TO} := fun i h => own_ok' i (Nat.zero_le i) h

theorem root_lim : LimOk {k} [] {RL} :=
  limOk_of_clash (i1 := {r[0]}) (j1 := {r[1]}) (j2 := {r[2]}) (by norm_num) (by norm_num) (by decide +kernel)

theorem root_edge : ∀ g, Fits {k} {RL} g → Tgt params dat [] g (2 * {cn}) :=
  rootB_spec (p := params) (by decide) (l := [{",".join("⟨%d,%d,%d⟩"%t for t in ed)}]) (by decide +kernel)

theorem facts : Facts params dat :=
  facts_of (by decide) (by decide) (by decide) words_ok own_ok root_lim (by decide) (by decide) root_edge
''')
    o.write(end)
