"""An independent outward proof of the one-reaction steady pressure data.
Standard Python only. No import of the original interval or profile code.
Input: the 11 candidate rational boxes and kappa entries in coexist_roots.tsv.
Coordinates u (velocity), Y (remaining fraction), two direct tangent systems.
Dyadic intervals and interval Taylor enclosures with a first-exit tube test.
The spectral and nonlinear assertions are not verified here.
"""
from pathlib import Path
from fractions import Fraction
from math import isqrt
import csv

if not __debug__:
    raise RuntimeError("Assertions must remain enabled.")
DATA=Path(__file__).resolve().parent/'data'
N=1<<144
def bound(l,h):
    assert type(l) is int and type(h) is int and l<=h
    o=object.__new__(I)
    o.l,o.h=l,h
    return o
def down(x):return int(Fraction(x)*N//1)
def up(x):return -int((-Fraction(x)*N)//1)
def box(lo,hi=None):
    return bound(down(lo),up(lo if hi is None else hi))
def coer(x):
    if isinstance(x,I):return x
    assert type(x) is int
    return bound(x*N,x*N)
def dec(z):
    y=str(abs(z)).zfill(24)
    return ('-' if z<0 else '')+y[:-23]+'.'+y[-23:]
class I:
    __slots__=('l','h')
    def __add__(a,b):
        b=coer(b);return bound(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a):return bound(-a.h,-a.l)
    def __sub__(a,b):return a+-coer(b)
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        if type(b) is int:
            return bound(a.l*b,a.h*b) if b>=0 else bound(a.h*b,a.l*b)
        b=coer(b)
        v=(a.l*b.l,a.h*b.h,a.l*b.h,a.h*b.l)
        return bound(min(v)//N,-(-max(v)//N))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=coer(b)
        assert b.l>0
        return bound((a.l*N)//(b.h if a.l>=0 else b.l),
                     -((-a.h*N)//(b.l if a.h>=0 else b.h)))
    def __rtruediv__(a,b):return coer(b)/a
    def inflate(a,width):return bound(a.l-width,a.h+width)
    def ends(a):return [dec(a.l*10**23//N),dec(-(-a.h*10**23//N))]
    def __repr__(a):return '['+', '.join(a.ends())+']'
    def inside(a,l,h):return up(l)<a.l and a.h<down(h)
ZERO,ONE=box(0),box(1)
R=box('5/4')
PSTAR=box('2.50645226')
def supersonic(s):
    # Univariate integer bisection on [2, 5/2]; F(U,s) decreases
    # strictly with U there, and increases with s.
    def polynomial(U,S):
        return (9*N*N-U*U)**5*U*U*S**4-4*5**5*N**16
    def root(x):
        left=2*N; right=5*N//2
        assert polynomial(left,x)>0 and polynomial(right,x)<0
        while right-left>1:
            c=(left+right)//2
            if polynomial(c,x)<0:right=c
            else:left=c
        return left,right
    return bound(root(s.l)[0],root(s.h)[1])
# Lists in this class are normalized Taylor coefficients. All operands
# within one call have equal length after lifting scalars.
class T:
    __slots__=('w',)
    def __init__(a,v):a.w=list(v)
    def lift(a,b):
        if isinstance(b,T):
            assert len(a.w)==len(b.w)
            return b
        return T([coer(b)]+[ZERO]*(len(a.w)-1))
    def __neg__(a):return T(-i for i in a.w)
    def __add__(a,b):
        if not isinstance(b,T):return T([a.w[0]+b]+a.w[1:])
        return T(i+j for i,j in zip(a.w,b.w))
    __radd__=__add__
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        if not isinstance(b,T):return T(i*b for i in a.w)
        return T(sum((a.w[i]*b.w[k-i] for i in range(k+1)),ZERO) for k in range(len(a.w)))
    __rmul__=__mul__
    def __truediv__(a,b):
        if not isinstance(b,T):return T(i/b for i in a.w)
        q=[]
        for j,v in enumerate(a.w):
            q.append((v-sum((q[i]*b.w[j-i] for i in range(j)),ZERO))/b.w[0])
        return T(q)

def rhs(r,X,k):
    u,y=X[:2]
    C=(49-4*y)/25-u*u/5
    D=C-u*u
    F=(y*k*2/5-2*u*C/r)/D
    G=-5*y*k/(2*u)
    ans=[F,G]
    for j in range(2,len(X),2):
        v,z=X[j:j+2]
        dC=-4*z/25-2*u*v/5
        h=z*k+(y if j==4 else 0)
        dF=(2*h/5-2*(v*C+u*dC)/r-F*(dC-2*u*v))/D
        dG=(-5*h/2-G*v)/u
        ans.extend((dF,dG))
    return ans
def init(s,k,variation):
    U=supersonic(s)
    u=3/(2*U)
    X=[u,ONE]
    if variation:
        Up=2*U*(9-U*U)/(s*(6*U*U-9))
        F,G=rhs(s,X,k)
        X.extend((-u*Up/U-F,-G,ZERO,ZERO))
    return X
def series(r,X,k,d):
    jets=[T([x]) for x in X]
    for j in range(d):
        rr=T([r]+([ONE]+[ZERO]*(j-1) if j else []))
        for z,t in zip(jets,rhs(rr,jets,k)):
            assert len(t.w)==j+1
            z.w.append(t.w[j]/(j+1))
    return jets
def terminal(X):
    u,y=X[:2]
    C=(49-4*y)/25-u*u/5
    p=10*C/(7*R*R*u)
    out=[p]
    for j in range(2,len(X),2):
        v,z=X[j:j+2]
        Ct=-4*z/25-2*u*v/5
        out.append(10*(Ct-C*v/u)/(7*R*R*u))
    return out
def profile(s,k,steps,d,variation):
    # On a tube |X_i-X_i(start)| <= M h test |F_i|<M strictly.
    # A first exit is then impossible. The normalized order-d coefficient
    # on this whole tube bounds the Taylor remainder of each component.
    X=init(s,k,variation)
    h=(R-s)/steps
    minV,maxV=100*N,-100*N
    for i in range(steps):
        r=s+h*i
        rr=bound(r.l,(r+h).h)
        radii=[2,5,15,60,4,10][:len(X)]
        tube=[x.inflate(m*h.h) for x,m in zip(X,radii)]
        f=rhs(rr,tube,k)
        for idx,(v,M) in enumerate(zip(f,radii)):
            assert v.inside(-M,M),(i,idx,v)
        # Enclose the same tube more tightly by the integral equation.
        tube=[a+bound(0,h.h)*b for a,b in zip(X,f)]
        f=rhs(rr,tube,k)
        u,y=tube[:2]
        C=(49-4*y)/25-u*u/5
        assert u.l>0 and C.l>up('1.33') and (C-u*u).l>0 and y.l>0
        vp=(-4*f[1]/25-12*u*f[0]/5-2*(C-u*u)/rr)/(rr*rr)
        minV=min(vp.l,minV);maxV=max(vp.h,maxV)
        a=series(r,X,k,d-1)
        b=series(rr,tube,k,d)
        X=[]
        for left,whole in zip(a,b):
            q=whole.w[d]
            for c in reversed(left.w):q=c+h*q
            X.append(q)
    return terminal(X),bound(minV,maxV)

def check():
    S=box('1.21126462','1.21126500')
    K=box('.99994','1.00006')
    def split(v):
        m=(v.l+v.h)//2
        return [bound(v.l,m),bound(m,v.h)]
    panels=[profile(s,k,512,3,True) for s in split(S) for k in split(K)]
    def hull(v):return bound(min(a.l for a in v),max(a.h for a in v))
    ps,pk=[hull([a[0][j] for a in panels]) for j in (1,2)]
    V=hull([a[1] for a in panels])
    print('P_s, P_k, Vprime:',ps,pk,V,flush=True)
    assert ps.inside('-4.681','-4.680') and pk.inside('-.01292','-.01286')
    assert V.inside('.016','.350')
    result=[['s_derivative',*ps.ends()],['k_derivative',*pk.ends()],['Vprime',*V.ends()]]
    def endpoint(s,k):
        return profile(s,k,12,11,False)[0][0]-PSTAR
    for i,(s,k) in enumerate([('1.21126462','1.00006'),('1.21126500','.99994')]):
        v=endpoint(box(s),box(k))
        assert v.l>0 if i==0 else v.h<0
        result.append(['corner_'+str(i),*v.ends()])
    with (DATA/'coexist_roots.tsv').open(encoding='utf8') as f:
        roots=list(csv.DictReader(f,delimiter='\t'))
    assert len(roots)==11
    last=S.l
    for i,t in enumerate(roots):
        assert int(t['order'])==i+1
        lo,hi=box(t['s_lo']),box(t['s_hi'])
        assert last<lo.l<hi.h<S.h
        assert Fraction(t['s_hi'])-Fraction(t['s_lo'])==Fraction(4,10**14)
        last=hi.h
        k=box(t['kappa'])
        assert Fraction(t['kappa'])==1-Fraction(i-5,10**5)
        a=endpoint(lo,k);b=endpoint(hi,k)
        print('Box',i+1,a,b,flush=True)
        assert a.l>up('8.8e-14') and b.h<down('-8.8e-14')
        for sign,v in [('L',a),('R',b)]:
            result.append([str(i+1)+sign,*v.ends()])
    # Pure rational proof for the switch margins on all allowed widths.
    # tanh(8/15) > 12/25 and sech^2(8/15)>7/10 by bounding exp(16/15).
    v=Fraction(16,15); L=Fraction(1); a=Fraction(1)
    for j in range(1,10):a=a*v/j;L+=a
    U=L+(a*v/10)/(1-v/11)
    assert (L-1)/(L+1)>Fraction(12,25)
    assert 4*U/(1+U)**2>Fraction(7,10)
    assert Fraction(6,25)-Fraction(1,28)>Fraction(1,5)
    assert Fraction('0.01286')*Fraction(1,5)>Fraction('0.0024')
    assert Fraction('0.01286')*19*Fraction('4.68')/Fraction('0.01292')>Fraction('4.681')
    assert 6*Fraction('1e-5')/3*Fraction('0.002')==Fraction('4e-8')
    with (DATA/'primitive_check.tsv').open('w',newline='',encoding='utf8') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['quantity','lower','upper']);w.writerows(result)
    print('PASS independent steady shooting only, 22 endpoint signs, 2 corners and switch margins')

if __name__=='__main__':check()
