from core_ext import search,combinations
from sympy import Symbol, pi,cos,minimal_polynomial,Poly
x=Symbol("x")
for n in (14,15):
    f=Poly(minimal_polynomial(2*cos(2*pi/n),x),x)
    A=[Poly(2,x),Poly(x,x)]
    for j in range(2,8):A.append((A[-1]*Poly(x,x)-A[-2]).rem(f))
    L=[2-z for z in A[1:]]
    sol={'f':list(map(str,reversed(f.all_coeffs()))),'lengths':[[str(z.nth(k)) for k in range(f.degree())] for z in L]}
    def canon(S):
        return min(tuple(sorted((a*t+b)%n for t in S))for a in [1,-1]for b in range(n))
    for R in combinations(range(n),n-12):
        if canon(R)!=R:continue
        Z=sorted(set(range(n))-set(R))
        pat=[min(j-i,n-j+i)-1 for i,j in combinations(Z,2)]
        assert set(pat)==set(range(7))
        pts=search(pat,sol)
        print(n,R,pts,flush=True)
        assert pts==n-11
