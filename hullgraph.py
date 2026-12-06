from long_pairs import enum
from itertools import combinations
from collections import Counter
import json,sys
n=int(sys.argv[1])
def graphs():
 for e in enum(n,2,18):
    S=[]
    for p in e:
        x=set(p)
        for y in S.copy():
            if x&y:x.update(y);S.remove(y)
        S.append(x)
    for r in range(1,len(S)+1):
        for sel in combinations(S,r):
            A=set.union(*sel)
            if len(A)<5:continue
            top=[p for p in e if p[0] in A]
            if len(top)>11:continue
            clean=[p for p in e if p[0] not in A]
            if clean and len(e)>=n:continue
            if not any(len(set(x+y))==4 for x,y in combinations(top,2)):continue
            yield top,clean
if __name__=='__main__':
 G=list(graphs())
 print(n,len(G),Counter(len(set(x for p in a for x in p)) for a,b in G))
 json.dump(G,open('hull%d.json'%n,'w'))
