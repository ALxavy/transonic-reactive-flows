"""Outward integer interval arithmetic. Standard library. Run without -O.
Encloses the true solution; uses no floats for any logical test.
Integer endpoints denote multiples of 10^(-20). Printed bounds are outward.
"""
if not __debug__: raise RuntimeError("Enable assertions: do not run with -O.")
from fractions import Fraction as F
from math import isqrt
B=10**20
def ceildiv(a,b):
    return -((-a)//b)
class I:
    __slots__=('lo','hi')
    def __init__(self,a,b=None):
        assert type(a) is int and (b is None or type(b) is int)
        self.lo=a
        self.hi=a if b is None else b
        assert self.lo<=self.hi
    def __add__(a,b):
        if not isinstance(b,I): b=I(b*B)
        return I(a.lo+b.lo,a.hi+b.hi)
    __radd__=__add__
    def __neg__(a):
        return I(-a.hi,-a.lo)
    def __sub__(a,b):
        return a+(-b)
    def __rsub__(a,b):
        return -a+b
    def __mul__(a,b):
        if not isinstance(b,I): b=I(b*B)
        p=a.lo*b.lo,a.lo*b.hi,a.hi*b.lo,a.hi*b.hi
        return I(min(p)//B,ceildiv(max(p),B))
    __rmul__=__mul__
    def __truediv__(a,b):
        if not isinstance(b,I): b=I(b*B)
        assert b.lo>0
        return a*I(B*B//b.hi,ceildiv(B*B,b.lo))
    def __rtruediv__(a,b):
        return I(b*B)/a
    def sqrt(a):
        assert a.lo>0
        return I(isqrt(a.lo*B),isqrt(a.hi*B-1)+1)
    def widen(a,d):
        return I(a.lo-d,a.hi+d)
    def __str__(a):
        def dec(n):
            return ('-' if n<0 else '')+str(abs(n)//10**9)+'.'+str(abs(n)%10**9).zfill(9)
        return '['+dec(a.lo//10**11)+', '+dec(ceildiv(a.hi,10**11))+']'
def frac(x,y=1):
    n=F(str(x))/y*B
    return I(n.numerator//n.denominator,ceildiv(n.numerator,n.denominator))
def box(l,h):
    return I(frac(l).lo,frac(h).hi)
A,b,H=frac(6,7),frac(2,7),frac(9,2)
R=frac(5,4)
def inlet(s):
    # Monotonicity of the supersonic branch. Integer sign of
    # (9-v^2)^5 v^2 r^4 - 4*5^5, v=V/B, r=t/B.
    def bound(t):
        lo,hi=2*B,3*B
        while hi-lo>1:
            V=(hi+lo)//2
            if (9*B*B-V*V)**5*V**2*t**4>4*5**5*B**16: lo=V
            else: hi=V
        return lo,hi
    u=I(bound(s.lo)[0],bound(s.hi)[1])
    def j(v): return A*v+b*H/v
    return u,I(j(I(u.lo)).lo,j(I(u.hi)).hi)
