"""Rigorous enclosures for the eleven roots in the paper. Python 3.10+.

The exploratory values in locate.csv only choose rational brackets. No
floating-point number or assumption about the locator is used as evidence.
Run with assertions enabled. The only libraries used are in the standard library.
"""
import csv
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from functools import lru_cache
from bisect import bisect_left
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
if not __debug__:
    raise RuntimeError("Assertions must be enabled (do not use -O).")
HERE = Path(__file__).resolve().parent
B = 10**48                       # fixed-point denominator
ORDER = 9                         # degree eight + ninth-order remainder

def ceil(a,b):
    return -((-a)//b)

class I:
    """Closed interval, endpoints stored as integers divided by B."""
    __slots__ = 'lo','hi'
    def __init__(self,lo,hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        assert type(lo) is int and type(self.hi) is int and lo <= self.hi
    def __add__(self,z):
        if type(z) is int:
            return I(self.lo+z*B,self.hi+z*B)
        return I(self.lo+z.lo,self.hi+z.hi)
    __radd__ = __add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self,z):
        return self+(-z)
    def __rsub__(self,z):
        return -self+z
    def __mul__(self,z):
        if type(z) is int:
            return I(self.lo*z,self.hi*z) if z>=0 else I(self.hi*z,self.lo*z)
        a,b,c,d=self.lo,self.hi,z.lo,z.hi
        v = a*c,a*d,b*c,b*d
        return I(min(v)//B,ceil(max(v),B))
    __rmul__ = __mul__
    def __truediv__(self,z):
        if type(z) is int:
            assert z>0
            return I(self.lo//z,ceil(self.hi,z))
        assert z.lo>0
        return self*I(B*B//z.hi,ceil(B*B,z.lo))
    def sqrt(self):
        assert self.lo>0
        return I(isqrt(self.lo*B),isqrt(self.hi*B-1)+1)
    def sign(self):
        assert self.hi<0 or self.lo>0, (self.lo,self.hi)
        return 1 if self.lo>0 else -1

def q(value,den=1):
    n=F(value)*B/den
    return I(n.numerator//n.denominator,ceil(n.numerator,n.denominator))

def supersonic_j(r):
    """U solves (9-U^2)^5 U^2 r^4 = 4*5^5; j increases with U."""
    assert B<r.lo<=r.hi<R.hi
    def isolate(x):
        l,h=2*B,3*B
        while h-l>1:
            z=(l+h)//2
            if (9*B*B-z*z)**5*z*z*x**4 > 4*5**5*B**16:
                l=z
            else:
                h=z
        return l,h
    def j(u):
        return A*u+b*H0/u
    return I(j(I(isolate(r.lo)[0])).lo,j(I(isolate(r.hi)[1])).hi)

@lru_cache(maxsize=None)
def exp_point(x):
    # Alternating series for exp(-z) with z in [0,1/4]. The two
    # consecutive partial sums have opposite error signs. Recover exp(-x)
    # by ten squarings, enclosing the exact value throughout.
    assert 0<=x<=256*B
    z=-I(x)/1024
    v=u=q(1)
    for j in range(1,32):
        u=u*z/j
        if j==31:
            lo=(v+u).lo
            hi=v.hi
        v=v+u
    y=I(lo,hi)
    for _ in range(10):
        y=y*y
    return I(max(0,y.lo),y.hi)

N,L=5,500
A,b,H0,R=q(6,7),q(2,7),q(9,2),q(5,4)
delta=q(1,10*N)
t1=F(2,5)/(80+F(1,10*N))/sum(L**j for j in range(N))
scales=[q(t1*L**j) for j in range(N)]
Wout=57*q(5).sqrt()/70+q(F(25,32)*t1/20)
assert 200*200**9*B*10**200 < 27**200

@lru_cache(maxsize=None)
def heat(left,right,hl,hh,order):
    """H_j = h^j H^(j)(tau)/j!, tau in [left,right]/B, h<0.
    H_0 = 4.9 - sum_i t_i(80+delta+80*x_i) exp(-x_i)."""
    tau,h=I(left,right),I(hl,hh)
    H=[q(49,10)]+[q(0) for _ in range(order)]
    for scale in scales:
        x=tau/scale
        v=-h/scale
        assert x.lo>=0 and h.hi<=0
        if x.lo>=200*B:
            # For y=x.lo/B >=200, every neglected term, including
            # H_0's heat tail, is bounded by 200*y^9*exp(-y)<1/B.
            # Each term has |h|, scale <=1, x<=2y, 0<=v<=y, order<=8.
            assert (x.hi<=2*x.lo and 0<=v.lo<=v.hi<=x.lo
                    and -h.lo<=B and scale.hi<=B and order<=8)
            H=[I(a.lo-1,a.hi+1) for a in H]
            continue
        e=I(exp_point(x.hi).lo,exp_point(x.lo).hi)
        H[0]=H[0]-scale*(80+delta+80*x)*e
        # g^(j)(tau)*h^j/j! = (delta+80*x-80*j)*exp(-x)*v^j/j!
        a=e
        for j in range(order):
            H[j+1]=H[j+1]+h*(delta+80*x-80*j)*a/(j+1)
            a=a*v/(j+1)
    return tuple(H)

def jets(r0,J0,H,h,order):
    """Taylor recurrence in z with tau=tau_0+h*z.
    r_z=h*u, r*J_z=2*b*h*(H-u^2/2), J*u=A*u^2+b*H."""
    r,J=[r0],[J0]
    d=(J0*J0-4*A*b*H[0]).sqrt()
    u=[2*b*H[0]/(J0+d)]
    assert 0<u[0].lo<=u[0].hi<2*B and r0.lo>0
    rate=2*u[0]*(J0-u[0])/r0
    assert 0<rate.lo<=rate.hi<6*B
    for j in range(order):
        if j>0:
            mix=sum((u[i]*u[j-i] for i in range(1,j)),I(0))
            adv=sum((J[i]*u[j-i] for i in range(1,j+1)),I(0))
            u.append((A*mix+b*H[j]-adv)/d)
        square=sum((u[i]*u[j-i] for i in range(j+1)),I(0))
        adv=sum((r[i]*J[j+1-i]*(j+1-i) for i in range(1,j+1)),I(0))
        r.append(h*u[j]/(j+1))
        J.append((b*h*(2*H[j]-square)-adv)/r0/(j+1))
    return r,J

def step(r,J,top,bottom):
    h=I(bottom)-top
    assert h.hi<0
    # Slab inclusion follows by a first-exit argument from the strict
    # bounds on both positive time derivatives tested in jets().
    rwide=I(r.lo+2*h.lo,r.hi)
    Jwide=I(J.lo+6*h.lo,J.hi)
    hw=heat(bottom,top.hi,h.lo,h.hi,ORDER-1)
    rw,jw=jets(rwide,Jwide,hw,h,ORDER)
    hs=heat(top.lo,top.hi,h.lo,h.hi,ORDER-2)
    rs,js=jets(r,J,hs,h,ORDER-1)
    return sum(rs,rw[-1]),sum(js,jw[-1])

def grid(m):
    knots=[0]
    while knots[-1] < B//20:
        knots.append(knots[-1]+(knots[-1]+scales[0].lo)//m)
    return knots

def backward(T,knots):
    """Shoot from r=R with exact prescribed exit pressure.
    The initial T may itself be an interval. Subsequent knots are fixed."""
    H=heat(T.lo,T.hi,0,0,0)[0]
    u=2*b*H/(Wout+(Wout*Wout+2*b*b*H).sqrt())
    r,J=R,Wout+u
    for k in range(bisect_left(knots,T.lo)-1,-1,-1):
        r,J=step(r,J,T,knots[k])
        T=I(knots[k])
    return J-supersonic_j(r),R-r

def time_endpoint(x):
    # Serialize exact tested mesh endpoints, never their rounded proxies.
    with localcontext() as c:
        c.prec=64
        value=format((Decimal(x)/Decimal(B)).normalize(),'E')
        assert F(value)==F(x,B)
        return value

def fmt(x,upper=False):
    with localcontext() as c:
        c.prec=15
        c.rounding=ROUND_CEILING if upper else ROUND_FLOOR
        return format(Decimal(x)/Decimal(B),'E')

def audit(m=8,eps=F(1,10**10)):
    with (HERE/'locate.csv').open(encoding='utf8') as f:
        guesses=list(csv.DictReader(f))
    assert len(guesses)==11
    knots=grid(m)
    tlast=llast=0
    out=[]
    for i,row in enumerate(guesses,1):
        t=F(row['t'])
        lo=q(t*(1-eps)).lo
        hi=q(t*(1+eps)).hi
        assert tlast<lo<hi<knots[-1]
        left=backward(I(lo),knots)[0]
        right=backward(I(hi),knots)[0]
        assert left.sign()*right.sign()==-1
        whole,ell=backward(I(lo,hi),knots)
        assert whole.lo<=0<=whole.hi and llast<ell.lo and ell.hi<B//4
        out.append([i,time_endpoint(lo),time_endpoint(hi),fmt(ell.lo),fmt(ell.hi,True),
                    fmt(left.lo),fmt(left.hi,True),fmt(right.lo),fmt(right.hi,True)])
        tlast,llast=hi,ell.hi
        print(i,fmt(ell.lo),fmt(ell.hi,True),left.sign(),right.sign(),flush=True)
    assert F(out[10][3]) > 25*10**12*F(out[0][4])
    return out

if __name__=='__main__':
    rows=audit()
    with (HERE/'certified.csv').open('w',newline='',encoding='utf8') as f:
        writer=csv.writer(f)
        writer.writerow(('i','t_lo','t_hi','distance_lo','distance_hi',
                         'residual_L_lo','residual_L_hi','residual_R_lo','residual_R_hi'))
        writer.writerows(rows)
    print('PASS: 11 disjoint intervals with opposite strict endpoint signs.')
