import json,itertools
from fractions import Fraction as F
from math import factorial,ceil
from pathlib import Path
import chart as gen
g=5;n=3*g+1;I=tuple(range(n+1))
_,cells,(G,R,Y,U)=gen.setup(g)
mp=[Y]+[gen.mul(U,tuple((i+j-1)%(n-1) if i<n-1 else i for i in I)) for j in range(1,n-2)]
step=[gen.inv(G),gen.inv(gen.mul(R,G))]
def coords(w,chain):
 r,o,s,b=chain
 arr=cells(w)
 assert arr[r]==b and o<=(1 if b else n-3) and s<(n-2 if o==0 else n)
 M=I
 for v in arr[:r]:M=tuple(M[j] for j in step[v])
 p=tuple(M[j] for j in mp[o])
 return p[s:n]+p[:s]+p[n:]
old=json.loads(Path('old17.json').read_text())
new=json.loads(Path('new17.json').read_text())
for item in new['cuts']:
 w=item['pattern'];a=item['first'];b=item['second']
 assert a[:2]<b[:2] and coords(w,a)==coords(w,b)
fs=['E'*old['R']]+[x['pattern'] for x in old['cert']+new['cuts']]
S,G=gen.graph(fs);a,b=new['r'];B=new['excess']
ok,d=gen.verify(G,a,b)
assert ok and max(d)==B and all(d[t]>=d[s]+a-b*c for s,e in enumerate(G) for t,c,_ in e)
assert gen.opt(G,F(*old['r']))[:1]==(F(a,b),)
assert B+a<=2*b
T=2*(g*g+g-1)-F(a,b);P=(T+2*g*g+2*F(B+2*a,b))/2; dl=(n-2)*T-2
value=n+1+(n+2)*factorial(n)-3+ceil((dl*factorial(n)-2*T*(n-1)-4*P)/(n*dl-2*T))
assert value==377929702571000
print('n17 conditional probe:',len(S),F(a,b),B,P,T,value)
json.dump(dict(potential=d,states=S),open('/tmp/potential568.json','w'))
