"""Classical j=0 ramification reverse-fibre checks; not kernel acceptance."""
import sympy as s

x,t,v,X,Y,l=s.symbols('x t v X Y l')
f=x**3-t*x**2+4
assert s.discriminant(f,x)==16*t**3-432
assert s.expand(f.subs(t,3*v)-(x-2*v)**2*(x+v))==4-4*v**3
assert s.expand((x**3+4)**3-27*x**6-(x**3+1)*(x**3-8)**2)==0
assert s.expand((x**3+4)**3-27*x**6).subs(x**3,8)==0

def check(p):
    w=next(a for a in range(2,p) if (a*a+a+1)%p==0)
    l=(1-w)%p
    pts=[None]+[(x,y) for x in range(p) for y in range(p) if (y*y-x**3-1)%p==0]
    def neg(P): return None if P is None else (P[0],-P[1]%p)
    def add(P,Q):
        if P is None: return Q
        if Q is None: return P
        x,y=P; a,b=Q
        if x==a and (y+b)%p==0: return None
        m=((b-y)*pow(a-x,-1,p) if x!=a else 3*x*x*pow(2*y,-1,p))%p
        X=(m*m-x-a)%p
        return X,(m*(x-X)-y)%p
    def phi(P): return add(P,neg(None if P is None else (w*P[0]%p,P[1])))
    fibres={Q:set() for Q in pts}
    for P in pts: fibres[phi(P)].add(P)
    exceptional=0
    for Q,actual in fibres.items():
        if Q is None: inverse={None,(0,1),(0,p-1)}
        else:
            X,Y=Q; t=l*l*X%p; inverse=set()
            if Y==0:
                v=t*pow(3,-1,p)%p
                assert v**3%p==1
                inverse={(-v%p,0),(2*v%p,3),(2*v%p,-3%p)}
                exceptional+=1
            else:
                for x in range(p):
                    if (x**3-t*x*x+4)%p: continue
                    assert x and (x**3-8)%p
                    y=l**3*x**3*Y*pow((x**3-8)%p,-1,p)%p
                    assert (y*y-x**3-1)%p==0
                    inverse.add((x,y))
        assert inverse==actual
        assert len(actual) in (0,3)
    return len(pts),exceptional,sum(bool(f) for f in fibres.values())

if __name__=='__main__':
    primes=[p for p in s.primerange(5,160) if p%3==1]
    counts=[check(p) for p in primes]
    print('PASS: 4 symbolic identities;',len(primes),'split primes;',sum(c[0] for c in counts),'targets;',sum(c[1] for c in counts),'exceptional affine targets;',sum(c[2] for c in counts),'inhabited rational fibres')
