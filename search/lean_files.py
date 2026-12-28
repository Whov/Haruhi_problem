import sys,os,math
cert=sys.argv[1]; out=sys.argv[2]; os.makedirs(out,exist_ok=True)
NAME=sys.argv[3] # e.g. GapN13
f=open(cert); L=lambda: list(map(int,f.readline().split()))
k,cn,bn,q,RL,nW=L(); root=L()
words=[]
for i in range(nW):
    st,ln=L(); C=L(); V=L(); S=L(); M=L(); w=f.readline().split(); P=L()
    pcs=[]; x=1
    for _ in range(P[0]):
        m,fi,fj,via,nt=P[x:x+5]; x+=5; t=[]
        for _ in range(nt): t.append(tuple(P[x:x+3])); x+=3
        pcs.append((m,fi,fj,via,t))
    words.append((st,ln,C,V,S,M,pcs))
print(k,cn,bn,q,RL,nW,file=sys.stderr)
W=40
def pack(l):
    return int.from_bytes(b''.join(x.to_bytes(5,'little') for x in l),'little')
def tree(l):
    return "(.l %s)"%l[0] if len(l)==1 else "(.n %s %s)"%(tree(l[0::2]),tree(l[1::2]))
CH=64
def chunks(l,n): return [l[i:i+n] for i in range(0,len(l),n)]
def pad(l,z):
    n=1
    while n<len(l): n*=2
    return l+[z]*(n-len(l))
ns="namespace SuperpermLowerBounds.Tropic.GapA.%s\n"%NAME
end="\nend SuperpermLowerBounds.Tropic.GapA.%s\n"%NAME
B=chunks(words,CH)
DC=4  # chunks per data file (the Almanac takes at most 4 MiB per Lean file)
for a in range(0,len(B),DC):
    with open(f"{out}/Data{a//DC}.lean","w") as o:
        o.write("import GapTree\n\n/-! Generated. The packed words `c`, potentials `v` and scores `q`. -/\n\n"+ns)
        for b in range(a,min(len(B),a+DC)):
            ws=B[b]
            o.write("\ndef c%d : Tr Nat := %s\n"%(b,tree(pad([hex(pack(w[2])) for w in ws],"0"))))
            o.write("\ndef v%d : Tr Nat := %s\n"%(b,tree(pad([hex(pack(w[3])) for w in ws],"0"))))
            o.write("\ndef q%d : Tr Nat := %s\n"%(b,tree(pad([hex(pack([s*128+m for s,m in zip(w[4],w[5])])) for w in ws],"0"))))
            o.write("\ndef e%d : Tr Nat := %s\n"%(b,tree(pad([hex(pack([x//32 for x in w[2]])) for w in ws],"0"))))
            o.write("\ndef l%d : Tr Nat := %s\n"%(b,tree(pad([str(w[0]+1024*8*w[1]) for w in ws],"0"))))
        o.write(end)
nD=(len(B)+DC-1)//DC
# tables
def step(v,d):
    k=len(v); r=k-2-d; p=v[:-1]; p=p[r:]+p[:r]; x=p+[v[-1]]; x=x[k-1:]+x[:k-1]; a,b,c=x[:3]; return x[3:]+[c,b,a]
def stream(v,n):
    for i in range(n): v=step(v,2 if i%(k-3)==0 else 0)
    return v
idv=list(range(1,k+1))
pl=lambda c: (k-3)*c+k-4 if c<32 else (k-3)*(c-32)+k-5
GT=[stream(idv,pl(g)) for g in range(64)]
LT=[stream(idv,l) for l in range(RL+1)]
def lst(l): return "["+",".join(map(str,l))+"]"
sh=lambda s:[4*(k-x) for x in s]
with open(f"{out}/Dat.lean","w") as o:
    o.write("import GapFast\n"+"".join(f"import {NAME}.Data{i}\n" for i in range(nD))+"\n/-! Generated. The certificate and the tables. -/\n\n"+ns+"\nopen GapEval\n")
    o.write(f"\ndef params : P where\n  k := {k}\n  cn := {cn}\n  bn := {bn}\n  q := {q}\n")
    z="(.l 0)"
    for x in "cevql":
        o.write(f"\ndef t{x} : Tr (Tr Nat) := {tree(pad([f'{x}{b}' for b in range(len(B))],z))}\n")
    o.write(f'''
noncomputable def look (t : Tr (Tr Nat)) (i : Nat) : Nat := (t.get (Nat.div i {CH})).get (Nat.mod i {CH})

noncomputable def dat : Dat where
  nC := {nW}
  RL := {RL}
  st i := Nat.mod (look tl i) 8192
  len i := Nat.div (look tl i) 8192
  C := look tc
  E := look te
  V i := Nat.shiftLeft (look tv i) (Nat.mul 40 (Nat.mod (look tl i) 8192))
  Q i := Nat.shiftLeft (look tq i) (Nat.mul 40 (Nat.mod (look tl i) 8192))

def gtT : Tr (List Nat) := {tree(pad([lst(sh(s)) for s in GT],'[]'))}
def ltT : Tr (List Nat) := {tree(pad([lst(sh(s)) for s in LT],'[]'))}

theorem gt_ok : ∀ g < 64, IsTab {k} (stream {k} (pl {k} g)) (gtT.get g) := by
  have key : ∀ g < 64, tabB {k} (stream {k} (pl {k} g))
      (((gtT.get g).map fun s => {k} - s / 4)) (gtT.get g) = true := by decide +kernel
  exact fun g hg => tabB_spec (by norm_num) (by norm_num) (key g hg)

theorem lt_ok : ∀ l < {RL+1}, IsTab {k} (stream {k} l) (ltT.get l) := by
  have key : ∀ l < {RL+1}, tabB {k} (stream {k} l) ((ltT.get l).map fun s => {k} - s / 4) (ltT.get l) = true := by
    decide +kernel
  exact fun l hl => tabB_spec (by norm_num) (by norm_num) (key l hl)

noncomputable def tabs : Tabs {k} := ⟨64, {RL+1}, gtT.get, ltT.get, gt_ok, lt_ok⟩
'''.replace("Gap.stream","stream"))
    o.write(end)
# checks
def tg(t): return "⟨%d,%d,%d⟩"%t
def pc(p): return "⟨%d,%d,%d,%s,[%s]⟩"%(p[0],p[1],p[2],"true" if p[3] else "false",",".join(map(tg,p[4])))
SC=int(os.environ.get("SC","16"))
J=max(w[1] for w in words)+1; I=nW
print('J',J,'I',I,file=sys.stderr)
def enc(pcs):
    f=[]
    for m,i,j,via,ts in reversed(pcs):
        for g,ti,tj in reversed(ts):
            assert ti<I and tj<J and g<64
            f.append(3*(tj+J*(ti+I*g)))
        assert i<I and j<J
        f.append((2 if via else 1)+3*(j+J*(i+I*m)))
    assert max(f)<2**40
    return hex(pack([len(f)]+f))
R=chunks(list(range(nW)),SC)
FC=8
for a in range(0,len(R),FC):
    with open(f"{out}/Chk{a//FC}.lean","w") as o:
        o.write(f"import {NAME}.Dat\n\n/-! Generated. The stretches of the words, as numbers (see `dec`). -/\n\n"+ns)
        for b in range(a,min(len(R),a+FC)):
            o.write(f"\ntheorem w{b} : ∀ i, {R[b][0]} ≤ i → i < {R[b][-1]+1} → ∃ l, wordB params dat i l = true :=\n  wordsF_spec (p := params) (by decide) {J} {I} (ls := [\n")
            o.write(",\n".join("    "+enc(words[i][6]) for i in R[b]))
            o.write("]) (by decide +kernel)\n")
        o.write(end)
# collisions
def rot(c): return tuple(c[c.index(k)+1:]+c[:c.index(k)+1])
def adv(v,j): p=v[:-1]; return p[j:]+p[:j]+[v[-1]]
first={}
for i1 in range(k-3):
    e=LT[i1] if i1<=RL else None
    for j1 in range(k-1-(2 if i1==0 else 0)): first[rot(adv(e,j1))]=(i1,j1)
GI=[[x-1 for x in s] for s in GT]; LI=[[x-1 for x in s] for s in LT]
wit=[]; cache={}
for i,(st,ln,C,V,S,M,p) in enumerate(words):
    v=idv
    for g in C:
        t=GI[g]; v=[v[x] for x in t]
    l=M[-1]; t=LI[l]; v=[v[x] for x in t]
    r=None
    for j2 in range(k-1-(2 if l%(k-3)==0 else 0)):
        z=first.get(rot(adv(v,j2)))
        if z and z[0]<pl(C[0]): r=(z[0],z[1],j2); break
    if r is None: print("no witness",i,l,C[:5],file=sys.stderr); r=(0,0,0)
    wit.append(r)
OC=32
RO=chunks(list(range(nW)),OC)
for a in range(0,len(RO),7):
    with open(f"{out}/Own{a//7}.lean","w") as o:
        o.write(f"import {NAME}.Dat\n\n/-! Generated. The collisions at the ends of the words. -/\n\n"+ns)
        for b in range(a,min(len(RO),a+7)):
            o.write(f"\ntheorem o{b} : ∀ i, {RO[b][0]} ≤ i → i < {RO[b][-1]+1} →\n    LimOk {k} (dat.word i (dat.len i)) (dat.lim i (dat.len i)) :=\n  ownsB_spec (by norm_num) (by norm_num) tabs (ls := [")
            o.write(",".join("⟨%d,%d,%d⟩"%wit[i] for i in RO[b])+"]) (by decide +kernel)\n")
        o.write(end)
nChk=(len(R)+FC-1)//FC; nOwn=(len(RO)+6)//7
# all together
def split(names,rs,stmt):
    s="  rcases lt_or_ge i %d with h | h\n"
    return s
with open(f"{out}/All.lean","w") as o:
    o.write("".join(f"import {NAME}.Chk{i}\n" for i in range(nChk))+"".join(f"import {NAME}.Own{i}\n" for i in range(nOwn))+"\n/-! Generated. All facts of the certificate. -/\n\n"+ns)
    def comb(name,typ,rs,nm):
        # binary splitting
        def rec(lo,hi,ind):
            if hi-lo==1: return ind+f"exact {nm}{lo} i (by omega) (by omega)\n"
            mid=(lo+hi)//2
            return ind+f"rcases Nat.lt_or_ge i {rs[mid][0]} with h{lo}_{hi} | h{lo}_{hi}\n"+ind+"· "+rec(lo,mid,ind+"  ").lstrip()+ind+"· "+rec(mid,hi,ind+"  ").lstrip()
        o.write(f"\ntheorem {name} : ∀ i < {nW}, {typ} := by\n  intro i h\n"+rec(0,len(rs),"  "))
    comb("words_ok","∃ l, wordB params dat i l = true",R,"w")
    comb("own_ok",f"LimOk {k} (dat.word i (dat.len i)) (dat.lim i (dat.len i))",RO,"o")
    n=root[0]; ed=[tuple(root[1+3*i:4+3*i]) for i in range(n)]
    v=LT[RL]; r=None
    for j2 in range(k-1-(2 if RL%(k-3)==0 else 0)):
        z=first.get(rot(adv(v,j2)))
        if z: r=(z[0],z[1],j2)
    print("root witness",r,ed,file=sys.stderr)
    o.write(f'''
theorem root_lim : LimOk {k} [] {RL} :=
  limOk_of_clash (i1 := {r[0]}) (j1 := {r[1]}) (j2 := {r[2]}) (by norm_num) (by norm_num) (by decide +kernel)

theorem root_edge : ∀ g, Fits {k} {RL} g → Tgt params dat [] g (2 * {cn}) :=
  rootB_spec (p := params) (by decide) (l := [{",".join(map(tg,ed))}]) (by decide +kernel)

theorem facts : Facts params dat :=
  facts_of (by decide) (by decide) (by decide) words_ok own_ok root_lim (by decide) (by decide) root_edge
''')
    o.write(end)
print("files",nD,nChk,nOwn,file=sys.stderr)
