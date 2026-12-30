"""One strictly exothermic chain with eleven shock locations at p=2.331.

All steps have the same physical rate 3600. The argument x is 3600*t, where
t denotes physical residence time. Addresses both roots and pressure signs.
Run without -O. Only the plotting data and search for centers use floats.
"""
from pathlib import Path
from functools import lru_cache
from math import sqrt, exp, factorial, comb
import csv
from boxmath import I, frac as f, box, inlet, B, R, A, b, H

L,K=88,3600
UNIT=100000
EXTRA={3:1800,12:4300,30:7300,56:9600,88:16912}
assert L+sum(EXTRA.values())==40000
TARGET=f('2.331')
XS=('0','1','3.5','8','14.5','24','35','48','62.5','75','100','126')
OUT=Path(__file__).resolve().parent/'data'

@lru_cache(maxsize=20000)
def numerical_profile(x):
    p=exp(-x)
    cumulative=p
    heat=flux=0.
    for i in range(1,L+1):
        if i in EXTRA:
            heat+=EXTRA[i]*(1-cumulative)
            flux+=EXTRA[i]*p
        if i<L:
            p*=x/i
            cumulative+=p
    heat+=x*(cumulative-p)+L*(1-cumulative)
    flux+=cumulative
    return 4.5+heat/UNIT,K*flux/UNIT

def numerical_upstream(s):
    lo,hi=2.,sqrt(5)
    for _ in range(50):
        v=(lo+hi)*.5
        if v*v*(9-v*v)**5*s**4>4*5**5:lo=v
        else:hi=v
    return 6*v/7+9/(7*v)

def speed(j,h):
    return (4*h/7)/(j+sqrt(j*j-48*h/49))

def march(X,s,dx):
    r=s
    j=numerical_upstream(s)
    n=int(X/dx)
    for i in range(n+1):
        if i==n:
            if X-i*dx<1e-14:break
            h=(X-i*dx)/K
            h1=numerical_profile(i*dx)[0]
            h2=numerical_profile((i*dx+X)/2)[0]
            h3=numerical_profile(X)[0]
        else:
            h=dx/K
            h1=numerical_profile(i*dx)[0]
            h2=numerical_profile((i+.5)*dx)[0]
            h3=numerical_profile((i+1)*dx)[0]
        k1=speed(j,h1)
        l1=2*k1*(j-k1)/r
        j2=j+h*l1/2
        k2=speed(j2,h2)
        l2=2*k2*(j2-k2)/(r+.5*h*k1)
        j3=j+h*l2/2
        k3=speed(j3,h2)
        l3=2*k3*(j3-k3)/(r+.5*h*k2)
        j4=j+h*l3
        k4=speed(j4,h3)
        l4=2*k4*(j4-k4)/(r+h*k3)
        r+=h/6*(k1+2*(k2+k3)+k4)
        j+=h/6*(l1+2*(l2+l3)+l4)
    return r,1.28*(j-speed(j,numerical_profile(X)[0]))

def floating(X,dx=.125):
    s=1.25-.69*X/K
    for _ in range(8):
        r,p=march(X,s,dx)
        if abs(r-1.25)<4e-14:
            return s,p,numerical_profile(X)[1]
        s+=1.25-r
    raise RuntimeError('floating exit iteration did not converge')

def floating_roots():
    # Search only. Interval tests below establish the reported brackets.
    for i,(a,c) in enumerate(zip(XS,XS[1:]),1):
        lo,hi=float(a),float(c)
        for _ in range(31):
            mid=(lo+hi)/2
            s,p,g=floating(mid)
            if (p<2.331)==bool(i%2):lo=mid
            else:hi=mid
        X=mid
        for dx in (.0625,.03125):
            s,p,g=floating(X,dx)
            d=(floating(X+.0001,dx)[1]-floating(X-.0001,dx)[1])/.0002
            X-=(p-2.331)/d
        s,p,g=floating(X,.03125)
        yield i,X,s,p,g


CENTERS=(
    ('0.504308677','1.249906032316'),
    ('1.569312086','1.249707531661'),
    ('5.629006918','1.248949011195'),
    ('10.313496951','1.248071658174'),
    ('18.503119156','1.246528051241'),
    ('29.450474679','1.244454916612'),
    ('39.893213171','1.242455846785'),
    ('57.847300284','1.238993824485'),
    ('66.531596883','1.237297378569'),
    ('82.623998874','1.234132391219'),
    ('115.821687247','1.227414141491'))
def boxes():
    # Proved by the endpoint signs and order checks in verify().
    return [(i,f(x).widen(B//10**5),f(s).widen(B//10**8))
            for i,(x,s) in enumerate(CENTERS,1)]

EXT=10**120
SCALE=EXT//B
ZERO=f(0)
def unit(lo,hi):
    return I(lo//SCALE,-(-hi//SCALE))

@lru_cache(maxsize=8000)
def atomic(n):
    """Point n/B. Poisson probabilities use 120 decimal places internally."""
    assert 0<=n<=128*B
    # Exp(-x/256) with degree 94. The next term bounds the remainder.
    assert EXT<2**95*factorial(95)
    lo=hi=EXT
    for j in range(94,0,-1):
        den=256*j*B
        lo,hi=EXT+(-n*hi//den),EXT-n*lo//den
    lo-=1
    hi+=1
    for _ in range(8):
        lo,hi=lo*lo//EXT,-(-(hi*hi)//EXT)
    # p_j=x p_{j-1}/j. Track only the CDFs needed for H.
    pl,ph=0,0
    heat=ZERO
    pm=[]
    for j in range(L):
        if j:
            den=B*j
            lo,hi=n*lo//den,-(-n*hi//den)
        pm.append(unit(lo,hi))
        pl+=lo
        ph+=hi
        if j+1 in EXTRA:
            heat+=EXTRA[j+1]*(1-unit(pl,ph))
    cdf=unit(pl,ph)
    # E[min(Poisson(x),L)] = x P(Poisson(x)<=L-2)+L P(Poisson(x)>=L).
    heat+=I(n)*(cdf-pm[-1])+L*(1-cdf)
    return H+heat/UNIT,cdf,pm

def profiles(x,degree=4):
    """Interval coefficients for H through H^(degree)/degree! in phase x.
    Pass one interval I inside [0,128]. The heat rate is K*H_1.
    """
    assert 0<=x.lo<=x.hi<=128*B
    hl,cl,pl=atomic(x.lo)
    hr,cr,pr=atomic(x.hi)
    result=[I(hl.lo,hr.hi)]
    probs={}
    def pm(j):
        if j<0:return ZERO
        if j in probs:return probs[j]
        a,b0=pl[j],pr[j]
        hi=max(a.hi,b0.hi)
        # p_j is unimodal with maximum at x=j.
        if x.lo<j*B<x.hi:
            hi=max(hi,atomic(j*B)[2][j].hi)
        probs[j]=I(min(a.lo,b0.lo),hi)
        return probs[j]
    def diff(j,n):
        return sum(((-1)**(n-i))*comb(n,i)*pm(j-i) for i in range(n+1))
    for n in range(1,degree+1):
        # d/dx sum(p_0,...,p_{L-1}) = -p_{L-1}.
        val=I(cr.lo,cl.hi) if n==1 else -diff(L-1,n-2)
        val+=sum(w*diff(j-1,n-1) for j,w in EXTRA.items())
        result.append(val/(UNIT*factorial(n)))
    return result


def coefficients(r0,j0,hs,order):
    # Ratios of successive Taylor coefficients from the differential and
    # algebraic equations. hs[n] denotes the coefficient of (x-x0)^n in H.
    r,j=[r0],[j0]
    d=(j0*j0-4*A*b*hs[0]).sqrt()
    u=[2*b*hs[0]/(j0+d)]
    for n in range(1,order+1):
        r.append(u[n-1]/(K*n))
        T=hs[n-1]-sum(u[l]*u[n-1-l] for l in range(n))/2
        S=sum((n-l)*r[l]*j[n-l] for l in range(1,n))
        j.append((2*b*T/K-S)/(n*r0))
        if n<order:
            V=sum((A*u[l]-j[l])*u[n-l] for l in range(1,n))
            u.append((b*hs[n]-j[n]*u[0]+V)/d)
    return r,j

def propagate(X,s0,n):
    """Taylor integration of r,J with certified fifth-order remainders."""
    assert X.lo==X.hi and s0.lo==s0.hi and X.lo>0
    r,j=s0,inlet(s0)[1]
    cr,cj=f('.001'),f('.002')
    for i in range(n):
        # Exact grid on multiples of 1/B, last node exactly X.
        l=X.lo*i//n
        h=X.lo*(i+1)//n
        step=I(h-l)
        assert step.lo>0
        rr=r.widen((cr*step).hi+1)
        jj=j.widen((cj*step).hi+1)
        T=profiles(I(l,h),4)
        Rc,Jc=coefficients(rr,jj,T,5)
        assert 0<Rc[1].lo<=Rc[1].hi<cr.lo
        assert 0<Jc[1].lo<=Jc[1].hi<cj.lo
        r0,j0=coefficients(r,j,profiles(I(l),3),4)
        r,j=Rc[5],Jc[5]
        for q in range(4,-1,-1):
            r=r0[q]+step*r
            j=j0[q]+step*j
    return r,j

def anchor(X,s0,sub=8):
    assert s0.lo>=f('1.225').hi
    n=max(12,-(-(X.hi*sub)//B))
    r,j=propagate(X,s0,n)
    dr=R-r
    assert dr.lo>0,(str(X),str(dr*10**9))
    # At fixed X, r_s=eta, dJ/dr=beta, where .989<eta<=1 and .31<beta<.48.
    s=s0+dr/box('.989',1)
    J=j+box('.31','.48')*dr
    hs=profiles(X,0)[0]
    u=2*b*hs/(J+(J*J-4*A*b*hs).sqrt())
    return s,2*(J-u)/(R*R),n


TEST_S=('1.25','1.249813662977','1.249347091172','1.248505336130',
        '1.247283761388','1.245489241921','1.243394472062',
        '1.240898455069','1.238086302398','1.235636329562',
        '1.230636004508','1.225347069771')

def decimal(n):
    """Exact decimal representation of the endpoint n*10**(-20)."""
    sign='-' if n<0 else ''
    a,b1=divmod(abs(n),B)
    return sign+str(a)+'.'+str(b1).zfill(20)

def endpoints(x):
    return [decimal(x.lo),decimal(x.hi)]

def write_table(filename,names,records):
    with (OUT/filename).open('w',encoding='utf-8',newline='') as dst:
        writer=csv.writer(dst,delimiter='\t',lineterminator='\n')
        writer.writerow(names.split())
        writer.writerows(records)

def frozen():
    j=inlet(R)[1]
    u=2*b*H/(j+(j*j-4*A*b*H).sqrt())
    return 2*(j-u)/(R*R)

def verify_crossings():
    # At every possible contact with Gamma, 0<Gamma_X<480/3600=2/15.
    # The sign of (g-Gamma)_X can therefore be bounded on each quarter cell.
    runs=[]
    for i in range(504):
        X=I(i*B//4,(i+1)*B//4)
        y=profiles(X,2)
        g=K*y[1]
        if g.hi<10*B or g.lo>153*B//10:
            continue
        derivative=2*K*y[2]
        assert 15*derivative.lo>2*B or derivative.hi<0,i
        sign=1 if derivative.lo>0 else -1
        if not runs or runs[-1][0]!=sign:
            runs.append([sign,i,i+1])
        else:
            runs[-1][2]=i+1
    assert runs==[[1,3,6],[-1,11,16],[1,29,36],[-1,52,61],[1,92,102],
                  [-1,131,144],[1,187,202],[-1,239,258],[1,295,310],[-1,387,403]]
    # For X>=126 all the p_j, j=0,...,87, decrease. Gamma>8.14.
    assert (K*profiles(f(126),1)[1]).hi<f('.03').lo
    print('All possible contact cells have 10 successive direction groups.')

def verify():
    trial=[]
    print('Certified alternating pressure tests: x, s, 1000*(P-P_target)')
    for i,(x,c) in enumerate(zip(XS,TEST_S)):
        X=f(x)
        if i:
            s0=f(c)-f('5e-9')
            s,p,n=anchor(X,s0,6)
        else:
            s0,s,p,n=R,R,frozen(),0
        residual=p-TARGET
        assert ((1 if i%2 else -1)*residual).lo>f('.00012').hi
        assert s.lo>f('1.225').hi
        if i:assert s.hi<R.lo
        print(x,s,residual*1000,flush=True)
        rate=K*profiles(X,1)[1]
        trial.append([x,decimal(s0.lo),n,*endpoints(X/K),*endpoints(s),
                      *endpoints(p),*endpoints(rate),*endpoints(residual*1000)])
    assert len(trial)==12
    write_table('many_example.tsv',
        'X s0 N t_lo t_hi s_lo s_hi p_lo p_hi g_lo g_hi scaled_dp_lo scaled_dp_hi',trial)
    verify_crossings()
    table=[]
    for (i,X,S),(xc,sc) in zip(boxes(),CENTERS):
        assert f(XS[i-1]).hi<X.lo<X.hi<f(XS[i]).lo
        s0=f(sc)-f('5e-9')
        signs=[]
        for side,x in [(-1,X.lo),(1,X.hi)]:
            s,p,n=anchor(I(x),s0,6)
            residual=p-TARGET
            oriented=residual*(side if i%2 else -side)
            assert oriented.lo>f('2.27e-9').hi
            assert S.lo<s.lo<=s.hi<S.hi
            assert max(abs(s.lo-f(sc).lo),abs(s.hi-f(sc).hi))<f('2.1e-9').lo
            signs.extend([n,*endpoints(residual*10**9)])
        # X increases as s decreases. Between the two X endpoints the same
        # position box is valid, even before uniqueness of the root is used.
        g=K*profiles(X,1)[1]
        if i%2:assert g.hi<10*B
        else:assert g.lo>153*B//10
        table.append([i,xc,sc,*endpoints(X),*endpoints(X/K),*endpoints(S),
                      *endpoints(g),*signs])
        print('Root',i,'X',X,'s',S,'g',g,flush=True)
    write_table('many_roots.tsv',
        'i X_c s_c X_lo X_hi t_lo t_hi s_lo s_hi g_lo g_hi '
        'N_left dp_left_lo_1e9 dp_left_hi_1e9 N_right dp_right_lo_1e9 dp_right_hi_1e9',
        table)
    print('All 11 roots bracketed with outward integer arithmetic.',flush=True)

def curve():
    # Plot data only. The proof in verify() uses none of these floating values.
    with (OUT/'many_curve.dat').open('w',encoding='ascii',newline='') as dst:
        dst.write('s t p g\n')
        prev=2.
        for i in range(126*16+1):
            x=i/16
            s,p,g=floating(x,.125)
            assert s<prev and g>0
            prev=s
            dst.write(f'{s:.16g} {x/K:.17g} {p:.16g} {g:.16g}\n')
    print('Plot data: 2017 uniformly spaced times on [0,0.035].')

if __name__=='__main__':
    import sys
    OUT.mkdir(exist_ok=True)
    verify()
    if '--checks-only' not in sys.argv:
        curve()


