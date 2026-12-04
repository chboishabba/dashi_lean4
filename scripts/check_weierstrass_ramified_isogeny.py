"""Exact Weierstrass ramification checks; no Lean kernel receipt."""
import sympy as s

x,y,w=s.symbols("x y w")
l=1-w
X=(x**3+4)/(l**2*x**2)
Y=y*(x**3-8)/(l**3*x**3)
m=2*y/(l*x)
def numerator_zero(expr):
    n,d=s.fraction(s.cancel(expr))
    n=s.rem(n,w*w+w+1,w)
    n=s.rem(n,y*y-x**3-1,y)
    assert s.expand(n)==0 and s.rem(d,w*w+w+1,w)!=0
for expr in [m*m-(1+w)*x-X, -y+m*(x-X)-Y,
             Y*Y-X**3-1, s.diff(X,x)*y-l*Y,
             x**3-l*l*X*x*x+4, l**6+27]:
    numerator_zero(expr)

def check_prime(p):
    w=next(a for a in range(2,p) if (a*a+a+1)%p==0)
    l=(1-w)%p
    pts=[None]+[(x,y) for x in range(p) for y in range(p)
                if (y*y-x*x*x-1)%p==0]
    def neg(P):
        return None if P is None else (P[0],-P[1]%p)
    def add(P,Q):
        if P is None: return Q
        if Q is None: return P
        x,y=P; a,b=Q
        if x==a and (y+b)%p==0: return None
        m=((b-y)*pow(a-x,-1,p) if x!=a else
           3*x*x*pow(2*y,-1,p))%p
        X=(m*m-x-a)%p
        return X,(m*(x-X)-y)%p
    def R(P):
        return None if P is None else (w*P[0]%p,P[1])
    def phi(P): return add(P,neg(R(P)))
    def dual(P): return add(P,neg(R(R(P))))
    for P in pts:
        assert add(add(P,R(P)),R(R(P))) is None
        assert dual(phi(P))==add(add(P,P),P)
        assert phi(phi(P))==neg(add(add(R(P),R(P)),R(P)))
        if P is None or P[0]==0:
            assert phi(P) is None
        else:
            x,y=P
            assert phi(P)==((x**3+4)*pow(l*l*x*x,-1,p)%p,
                y*(x**3-8)*pow(l**3*x**3,-1,p)%p)
    assert sum(phi(P) is None for P in pts)==3
    return len(pts)
primes=[p for p in s.primerange(5,160) if p%3==1]
n=sum(check_prime(p) for p in primes)
print(f"PASS: 6 symbolic identities; {n} points across {len(primes)} split primes")
