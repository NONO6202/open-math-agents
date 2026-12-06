"""Ten or eleven points on a circle. Exact cyclotomic and two-pentagon checks."""
from itertools import combinations,permutations
from sympy import Poly,Symbol,cyclotomic_poly,Matrix,resultant,gcd_list,factor,symbols,rem
z=Symbol('z')
for h in range(14,20):
    # z = exp(pi*i/h). Choose a prime admitting a primitive 2h-th root.
    from sympy import nextprime,primitive_root
    p=10**6
    while (p-1)%(2*h):p=int(nextprime(p))
    w=pow(int(primitive_root(p)),(p-1)//(2*h),p)
    A=[(pow(w,j,p)+pow(w,-j,p))%p for j in range(h+1)]
    assert len(set(A))==h+1
    B=A[2::2]
    f=Poly(cyclotomic_poly(2*h,z),z)
    a=[Poly(z**j+z**(2*h-j),z).rem(f) for j in range(h+1)]
    hits=set()
    for parity in [0,1]:
        J=list(range(parity,h+1,2))
        for i,j in combinations(J,2):
            for b,c in permutations(range(2,h+1,2),2):
                r=(A[b]-A[c])*pow(A[i]-A[j],-1,p)%p
                if (1-r*r+r*A[i]-A[b])%p:continue
                if sum((1-r*r+r*A[k])%p in B for k in J)<(5 if h==18 else 4):continue
                assert r in (1,p-1)
                sign=1 if r==1 else -1
                assert (a[b]-a[c]-sign*(a[i]-a[j])).is_zero
                assert (parity+(h if sign<0 else 0))%2==0
                hits.add((parity,sign))
    print(h,p,hits)
y,r,t,u,v=symbols('y r t u v')
def F(x):return x**5-5*x**3+5*x
L=y**2-5*y+5
P=L*(F(y-2)+t)
x=y-1-r*r
Q=(x**3+r*x**2-3*r**2*x-2*r**3)*(x**5-5*r**2*x**3+5*r**4*x+r**5*t)
R=Poly(rem(Q,P,y),y)
A,B=[Poly(R.nth(i),r).exquo(Poly(r-1,r)).as_expr()for i in (6,5)]
assert abs(resultant(A,B,r))==1280002500
x=y-1-u
P=L*(u*(F(y-2)-2)+v**2)
Q=x**5-5*u*x**3+5*u**2*x+u**2*v
R=Poly(rem(P,Q,y),y)
A,B=R.nth(4),R.nth(3)
assert factor(A)==5*u*(u-1)**2*(7*u-3)
from sympy import Rational
assert B.subs(u,Rational(3,7))==-Rational(720,2401)
assert factor(R.as_expr().subs(u,1))==(v-2)*(v+1)*L
T=Poly(A*A*Q-(A*y-5*A*(1+u)-B)*R.as_expr(),y)
assert T.degree()<=3
rows=[]
for i in range(4):
    H=Poly(T.nth(i),u,v).exquo(Poly(u*(u-1)**2,u,v))
    g=Poly(H.as_expr(),v)
    assert g.degree()<=2
    rows.append([g.nth(j)for j in (2,1,0)])
M=Matrix(rows)
d=factor(gcd_list([M[list(I),:].det()for I in combinations(range(4),3)]))
assert d==3125*u**4*(u-1)**3
print('Pentagons verified',d)

# At least eleven points on two rotated hexagons.
from sympy import groebner,QQ
def hexpoly(x):return x**6-6*x**4+9*x**2-2
x=y-1-u
Q=x**6-6*u*x**4+9*u**2*x**2-u**3*(2+z)
for t,power in [(z,4),(-z,3),(z*z-2,4)]:
    P=(y-1)*(y-3)*(y-4)*(hexpoly(y-2)-t)
    R=Poly(rem(P,Q,y),y)
    A,B=R.nth(5),R.nth(4)
    T=Poly(A*A*Q-(A*y-6*A*(1+u)-B)*R.as_expr(),y)
    assert T.degree()<=4
    G=groebner([T.nth(i) for i in range(5)],z,u,domain=QQ)
    assert factor(G.polys[-1].as_expr())==(u-1)**power
    print('Hexagons',t,power)
