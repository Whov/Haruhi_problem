"""Turn the contexts written by search.cpp into the notation of LazyN11.lean: python3 contexts.py in out"""
import sys
L=[l.split() for l in open(sys.argv[1])]
out=[]
for l in L:
    g=(int(l[0])+1)//2; out.append((len(l),[g]+[4*(int(x)%32)+int(x)//32 for x in l[1:]]))
out.sort()
open(sys.argv[2],'w').write(''.join(' '.join(map(str,o))+'\n' for _,o in out))
