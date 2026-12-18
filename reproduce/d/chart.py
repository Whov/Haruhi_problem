from collections import deque
from fractions import Fraction as F
from itertools import accumulate
from operator import itemgetter
import json
def graph(fs):
 S=sorted({w[:i] for w in fs for i in range(len(w))},key=lambda w:(len(w),w)); D={w:i for i,w in enumerate(S)}
 G=[]
 for w in S:
  row=[]
  for z,c in zip('EXYO',[0,1,1,2]):
   x=w+z
   if any(x.endswith(f) for f in fs):continue
   while x not in D:x=x[1:]
   row.append((D[x],c,z))
  G.append(row)
 return S,G
def verify(G,a,b):
 N=len(G); d=[-10**12]*N;d[0]=0;p=[None]*N;l=[0]*N;q=deque([0]);prev={0}
 while q:
  u=q.popleft();prev.remove(u)
  for v,c,z in G[u]:
   w=d[u]+a-b*c
   if w<=d[v]:continue
   d[v]=w;p[v]=(u,z);l[v]=1+l[u]
   if l[v]>=N:
    rep={};xyz=[];x=v
    while x not in rep and p[x] is not None:
     rep[x]=len(xyz);x,z=p[x];xyz.append(z)
    if x in rep:
     ret=''.join(xyz[rep[x]:][::-1])
     if a*len(ret)>b*sum(dict(E=0,X=1,Y=1,O=2)[z] for z in ret):return False,ret
   if v not in prev:q.append(v);prev.add(v)
 return True,d
def opt(G,r):
 lo=r;hi=F(1,3)
 for _ in range(34):
  x=(lo+hi)/2;a,b=x.as_integer_ratio()
  ok,d=verify(G,a,b)
  if ok:lo=x
  else:
   w=d;hi=F(sum(dict(E=0,X=1,Y=1,O=2)[z] for z in w),len(w))
   ok,D=verify(G,hi.numerator,hi.denominator)
   if ok:return hi,w,max(D)
 raise ValueError
def mul(p,q):return tuple(p[i] for i in q)
def inv(p):return tuple(p.index(i) for i in range(len(p)))
def setup(g):
 n=3*g+1;I=tuple(range(n+1));q=g*(2*g+1)
 G=tuple(0 if i==0 else 5 if i==1 else 4 if i==2 else i+3 if i+3<=n else 2 if i+2==n else 3 if i+1==n else 1 for i in I)
 R=tuple(i if i<=1 else i+1 if i<n else 2 for i in I)
 Y=tuple(i+3 if i<n-2 else 2 if i==n-2 else 1 if i==n-1 else 0 for i in I)
 U=tuple(1 if i==0 else i+2 if i<n-2 else 2 if i==n-2 else n if i==n-1 else 0 for i in I)
 rot=lambda c,k:tuple((i+k)%c if i<c else i for i in I)
 maps=[itemgetter(*(Y if not off else mul(U,rot(n-1,off-1)))) for off in range(n-2)]
 step=[itemgetter(*inv(G)),itemgetter(*inv(mul(R,G)))]
 def cells(w):return [b for z in w for j in (q-1-(z=='X'),g-1-(z=='Y')) for b in [0]*(j-1)+[1]]
 lens={z:len(cells(z)) for z in 'EXY'}
 def scan(w,rep=1):
  seen={};p=I; tile=0;starts=list(accumulate([0]+[lens[z] for z in w*rep]));best=None;bestlen=10**9
  for r,b in enumerate(cells(w*rep)):
   if r==starts[tile+1]:tile+=1
   for off,f in enumerate(maps[:-1] if b else maps):
    row=bytes(f(p));tail=row[:n];j=tail.index(min(tail));key=tail[j:]+tail[:j]+row[n:]
    there=seen.get(key)
    if there is not None:
     ot,orr,oo,oj,ob=there;span=tile-ot+1
     if span<bestlen and ot<len(w):
      for u in range(n-2 if oo==0 else n):
       t=(u+j-oj)%n
       if t<(n-2 if off==0 else n):
        bestlen=span;best=(ot,tile,(orr-starts[ot],oo,u,ob),(r-starts[ot],off,t,b));break
    seen[key]=(tile,r,off,j,b)
   p=step[b](p)
  return best
 return scan,cells,(G,R,Y,U)
def run(g,R,K):
 scan,cells,_=setup(g);fs=['E'*R];out=[];r=F(1,R)
 for i in range(K+1):
  S,G=graph(fs);r,w,c=opt(G,r);print(g,i,len(S),r,c,flush=True)
  if i==K:break
  z=scan(w,3) or scan(w,10); assert z
  u,v,a,b=z;cut=(w*10)[u:v+1];assert not any(f in cut for f in fs)
  fs.append(cut);out.append(dict(pattern=cut,first=a,second=b))
 json.dump(dict(graph=G,states=S,r=[r.numerator,r.denominator],intercept=c,R=R,cert=out),open(f'g{g}.json','w'))
if __name__=='__main__':run(5,30,7);run(6,19,8)
