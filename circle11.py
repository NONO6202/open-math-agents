from core_ext import search,combinations
from sympy import Symbol,pi,cos,minimal_polynomial,Poly
from collections import Counter
x=Symbol('x')
for n in (14,15,16,17):
 f=Poly(minimal_polynomial(2*cos(2*pi/n),x),x)
 A=[Poly(2,x),Poly(x,x)]
 for j in range(2,n//2+1):A.append((A[-1]*Poly(x,x)-A[-2]).rem(f))
 L=[2-z for z in A[1:]]
 sol={'f':list(map(str,reversed(f.all_coeffs()))),'lengths':[[str(z.nth(k))for k in range(f.degree())]for z in L]}
 def canon(S):
    return min(tuple(sorted((a*t+b)%n for t in S))for a in [1,-1]for b in range(n))
 cnt=Counter()
 for R in combinations(range(n),n-11):
    if canon(R)!=R:continue
    Z=sorted(set(range(n))-set(R))
    pat=[min(j-i,n-j+i)-1 for i,j in combinations(Z,2)]
    assert set(pat)==set(range(n//2))
    pts=search(pat,sol)
    cnt[pts]+=1
    assert pts<=max(5,n-11),(n,R,len(pts))
 print(n,cnt,flush=True)
