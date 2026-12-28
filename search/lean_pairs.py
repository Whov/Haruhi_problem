import sys
k,cn,bn,q=map(int,sys.argv[1:5]); out=sys.argv[5]; NAME=sys.argv[6]
A=q*(k-3)-cn
def step(v,d,t):
    r=k-2-d; p=v[:-1]; p=p[r:]+p[:r]; x=[v[-1]]+p; a,b,c=x[:3]
    return x[3:]+[[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]][t]
def cls(v,j): p=v[:-1]; p=p[j:]+p[:j]+[v[-1]]; i=p.index(k); return tuple(p[i+1:]+p[:i+1])
idv=list(range(1,k+1))
def nxF(f,m,d):
    if f==1 and (m>=1 or d==0): return 3
    fm=0 if m>=1 else f
    if d==0: return 0
    if d==1: return 2 if fm==2 else 1
    return 2
def isStd(m,d,t): return d==2 and t==4 and m<=k-4
w=lambda m,d: 2*q*(m+1)-A*d
letters=[(m,d,t) for m in range(k-2) for d in range(k-1) for t in range(5)]
info={}
for a in letters:
    m,d,t=a
    if d==0 and t==4: continue
    v=idv; seen={}
    ps=[(0,4)]*m+[(d,t)]; i=0; self_=False
    for (dd,tt) in ps:
        for j in range(k-1-dd):
            c=cls(v,j)
            if c in seen: self_=True
            else: seen[c]=(i,j)
        v=step(v,dd,tt); i+=1
    # now zeros
    rows=[]; mx=k-2; wit=None; bs={}
    for mm in range(k-2):
        hit=None
        cl=[cls(v,j) for j in range(k-1)]
        for j in range(k-1):
            if cl[j] in seen: hit=(j,)+seen[cl[j]]; break
        lo=0
        if hit: lo=k-1-hit[0]
        for dd in range(lo,k-1):
            for tt in range(5):
                if dd==0 and tt==4: continue
                z=cls(step(v,dd,tt),0)
                if z in seen: bs[(mm,dd,tt)]=seen[z]
                else:
                    # the piece itself (only blocks that are present)
                    for j in range(k-1-dd):
                        if cl[j]==z: bs[(mm,dd,tt)]=(i,j)
        if hit: mx=mm; wit=hit; break
        for j in range(k-1): seen[cl[j]]=(i,j)
        v=step(v,0,4); i+=1
    info[a]=(self_,mx,wit,bs)
T={}
start=2*q*(k-4)
need=set()
def relax(a,f,x,std):
    ch=False
    s,mx,wit,bs=info[a]
    for mm in range(min(mx+1,k-2)):
        lo=0
        if mm==mx: lo=k-1-wit[0]
        for d in range(lo,k-1):
            for t in range(5):
                if d==0 and t==4: continue
                if std and isStd(mm,d,t): continue
                g=nxF(f,mm,d)
                if g==3: continue
                if (mm,d,t) in bs: continue
                y=x+w(mm,d)
                if isStd(mm,d,t):
                    if y>2*cn: print("std fail",a,f,(mm,d,t),y-2*cn)
                    continue
                if y>T.get((mm,d,t,g),-10**18): T[(mm,d,t,g)]=y; ch=True
    return ch
for d in range(k-1):
    for t in range(5):
        if (d==0 and t==4): continue
        g=nxF(1,0,d)
        if g==3: continue
        y=start+w(0,d)
        if isStd(0,d,t):
            if y>2*cn: print("start std fail")
            continue
        T[(0,d,t,g)]=max(T.get((0,d,t,g),-10**18),y)
for m in range(k-3): relax((m,2,4),2,bn,True)
for it in range(300):
    ch=False
    for (a0,a1,a2,f),x in list(T.items()):
        if info[(a0,a1,a2)][0]: print("reached self colliding",a0,a1,a2)
        ch|=relax((a0,a1,a2),f,T[(a0,a1,a2,f)],False)
    if not ch: break
print("rounds",it,"T",len(T),min(T.values())/q,max(T.values())/q, "bs",sum(len(i[3]) for a,i in info.items()))
# ends and which bs are needed
OFF=max(0,-min(T.values()))+1
use={}
def ends(a,f,x,std):
    s,mx,wit,bs=info[a]; bad=0
    for mm in range(min(mx+1,k-2)):
        lo=k-1-wit[0] if mm==mx else 0
        for d in range(lo,k-1):
            if nxF(f,mm,d)==2 and not (std and d==2 and mm<=k-4) and x+w(mm,d)>bn: bad+=1
            for t in range(5):
                if d==0 and t==4: continue
                if std and isStd(mm,d,t): continue
                g=nxF(f,mm,d)
                if g==3: continue
                y=x+w(mm,d)
                ok = y<=2*cn if isStd(mm,d,t) else (mm,d,t,g) in T and y<=T[(mm,d,t,g)]
                if not ok:
                    if (mm,d,t) in bs: use.setdefault(a,{})[(mm,d,t)]=bs[(mm,d,t)]
                    else: print("NOT COVERED",a,f,mm,d,t)
    return bad
b=0
for m in range(k-3): b+=ends((m,2,4),2,bn,True)
for (a0,a1,a2,f),x in T.items(): b+=ends((a0,a1,a2),f,x,False)
print("bad ends",b,"bs used",sum(len(v) for v in use.values()),"OFF",OFF)
print("conds",w(k-4,2)==2*cn, bn+w(k-7,2)<=2*cn, w(k-5,2)<=0)
import pickle; pickle.dump((T,OFF,info,use),open('/tmp/pairs.pkl','wb'))
combos=sum((min(info[a[:3]][1],k-2))*(k-1)*5 for a in T); print("combos",combos)
# ---- Lean output
def tree(l): return "(.l %s)"%l[0] if len(l)==1 else "(.n %s %s)"%(tree(l[0::2]),tree(l[1::2]))
def pad(l,z):
    n=1
    while n<len(l): n*=2
    return l+[z]*(n-len(l))
nL=len(letters); N=[0]*(nL*3)
for (m,d,t,f),x in T.items(): N[((m*(k-1)+d)*5+t)*3+f]=x+OFF
used={a[:3] for a in T}|{(m,2,4) for m in range(k-3)}
cs=[]
for a in letters:
    if a not in used: cs.append("z"); continue
    s,mx,wit,bs=info[a]; wit=wit or (0,0,0)
    if s: print("self colliding used",a)
    b=",".join("⟨%d,%d,%d,%d,%d⟩"%(key+v) for key,v in sorted(use.get(a,{}).items()))
    cs.append("⟨%d,%d,%d,%d,[%s]⟩"%(mx,wit[0],wit[1],wit[2],b))
hd=f"import GapPair\nimport {NAME}.Dat\n\n/-! Generated. The letters other than perfect and short sections. -/\n\nnamespace SuperpermLowerBounds.Tropic.GapA.{NAME}\n"
import os
CH=k-1
with open(out+"/PairDat.lean","w") as o:
    o.write(hd+f"\ndef z : Lc := ⟨0,0,0,0,[]⟩\n\ndef off : Nat := {OFF}\n")
    o.write(f"\ndef potT : Tr Nat := {tree(pad([str(x) for x in N],'0'))}\n")
    per=(k-1)*5
    for m in range(k-2):
        o.write(f"\ndef lc{m} : Tr Lc := {tree(pad(cs[m*per:(m+1)*per],'z'))}\n")
    o.write(f"\ndef lcT : Tr (Tr Lc) := {tree(pad([f'lc{m}' for m in range(k-2)],'(.l z)'))}\n")
    o.write(f"\nnoncomputable def lcs (i : Nat) : Lc := (lcT.get (i / {per})).get (i % {per})\n\nend SuperpermLowerBounds.Tropic.GapA.{NAME}\n")
with open(out+"/Pairs.lean","w") as o:
    o.write(hd.replace("import GapPair\n",f"import {NAME}.PairDat\n"))
    o.write(f"\ntheorem start_ok : startB params potT.get off = true := by decide +kernel\n")
    for m in range(k-3): o.write(f"\ntheorem std{m} : stdLB params potT.get off lcs {m} = true := by decide +kernel\n")
    for m in range(k-2): o.write(f"\ntheorem row{m} : rowLB params potT.get off lcs {m} = true := by decide +kernel\n")
    o.write(f"\ntheorem pairs : PairFacts params (potF potT.get off) := by\n  refine pairFacts_of (cs := lcs) (by decide) (by decide) start_ok (fun m hm => ?_) (fun m hm => ?_) (by decide) (by decide)\n  · change m < {k} - 3 at hm\n    interval_cases m\n")
    for m in range(k-3): o.write(f"    · exact std{m}\n")
    o.write(f"  · change m < {k} - 2 at hm\n    interval_cases m\n")
    for m in range(k-2): o.write(f"    · exact row{m}\n")
    o.write(f"\nend SuperpermLowerBounds.Tropic.GapA.{NAME}\n")
