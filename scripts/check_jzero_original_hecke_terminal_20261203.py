#!/usr/bin/env python3
"""Independent exact controls only; no native kernel or infinite convergence claim."""
import sympy as S
from fractions import Fraction
from math import isqrt

x, y, z, w = S.symbols('x y z w', nonzero=True)
assert S.cancel((x*z)/(y*w)-(x/y)*(z/w)) == 0
assert S.cancel(1/(x/y)-y/x) == 0
print('PASS symbolic fraction multiplication and inverse')

# Independent E36 point count and conductor-normalized norm-p elements.
n = 0
a = []
for p in S.primerange(2, 300):
    if p in (2, 3):
        d = Fraction(1)
    else:
        ap = p+1-(1+sum(1 if (v := (x0**3+1)%p)==0 else
                       2 if pow(v,(p-1)//2,p)==1 else 0 for x0 in range(p)))
        d = 1-Fraction(ap,p*p)+Fraction(1,p**3)
        if p%3==2:
            assert ap==0
            tr=0
        else:
            cand=[]
            for i in range(-2*isqrt(p)-2,2*isqrt(p)+3):
                for j in range(-2*isqrt(p)-2,2*isqrt(p)+3):
                    if (i*i-i*j+j*j==p and (i-1)%2==0 and
                        j%2==0 and (i-1+j)%3==0):
                        cand.append((i,j))
            assert len(cand)==2
            tr=2*cand[0][0]-cand[0][1]
            assert tr==2*cand[1][0]-cand[1][1]==ap
        assert d==1-Fraction(tr,p*p)+Fraction(1,p**3)
    assert d!=0
    a.append(d)
    n+=1
    assert S.prod([1/x for x in a])==1/S.prod(a)
print(f'PASS {n} original-prime reciprocal prefix comparisons at s=2; independent local ray norm/trace')
