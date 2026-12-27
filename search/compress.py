import sys
s=open(sys.argv[1],'rb').read();n=len(s);H={};i=0;tok=[];K=6
def ext(a,b):  # match length of s[a:] and s[b:], a<b
    l=0;st=64
    while b+l<n:
        c=min(st,n-b-l)
        if s[a+l:a+l+c]==s[b+l:b+l+c]: l+=c;st=min(st*2,1<<16)
        elif c==1: return l
        else: st=c//2
    return l
while i<n:
    best=0;bd=0
    if i+K<=n:
        for j in reversed(H.get(s[i:i+K],[])):
            l=ext(j,i)
            if l>best:best=l;bd=i-j
    if best>=K: tok.append((best,bd));e=i+best
    else: tok.append((0,s[i]));e=i+1
    while i<e:
        if i+K<=n:
            L=H.setdefault(s[i:i+K],[])
            if len(L)>=24: del L[0:12]
            L.append(i)
        i+=1
C='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/'
def v(x):
    o=''
    while x>=32:o+=C[32+x%32];x//=32
    return o+C[x]
out=''.join(v(a)+v(b) for a,b in tok)
open(sys.argv[2],'w').write(out);print('bytes',n,'tokens',len(tok),'chars',len(out))
