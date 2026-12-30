"""Oxidizer-fed 88-stage chain. Outward integer boxes, no floating-point tests.

Run python oxi_check.py with boxmath.py, many_angular.py and many_example.py
in the same directory. The outlet pressure
test uses the analytical short-leg bounds 1 <= r_s <= 1.043 and
0.39 <= J_s/r_s <= 0.55 at fixed phase. The turning-point count uses the
derived bounds 5.61 < Gamma_2 < 7.61 and |Gamma_2,X| < .028 at contacts.
"""
import csv
from functools import lru_cache
from math import comb, factorial
from pathlib import Path
from boxmath import I, B, R, H, A, b, inlet, frac as f, box
from many_angular import gap

D, K, UNIT = 88, 2900, 100000
PEAKS = {3:1320, 12:4050, 30:7300, 56:11100, 88:16142}
assert D + sum(PEAKS.values()) == 40000
ZERO, TARGET = f(0), f('2.331')
OUT = Path(__file__).resolve().parent / 'data'
TEST = (
    ('0', '1.25'), ('1.2','1.24980562195014'),
    ('3','1.24951194898597'), ('8','1.24868345825775'),
    ('14.5','1.24757372732397'), ('24','1.24588599615752'),
    ('35','1.24381852196418'), ('48','1.24120977912996'),
    ('62.5','1.23804774074783'), ('75','1.23507931465836'),
    ('96','1.22958993759155'), ('110','1.22571657403418'))
ROOTS = (
    ('0.59122252891','1.24990434540123'),
    ('2.07319061856','1.24966350584515'),
    ('4.01039389454','1.24934593554408'),
    ('11.25883325587','1.24813249439049'),
    ('17.88061442443','1.24698094853460'),
    ('29.34735528942','1.24489940202413'),
    ('39.84662311801','1.24286444765122'),
    ('55.83813451780','1.23954153716188'),
    ('68.17656679422','1.23672430958794'),
    ('88.38049647969','1.23165620009163'),
    ('101.13093083104','1.22817297994915'))

PREC = 10**120
SCALE = PREC//B
assert PREC < 2**95*factorial(95)
NEEDED = {i-j for i in PEAKS for j in range(1,5) if i>=j}

def compact(lo, hi):
    return I(lo//SCALE, -(-hi//SCALE))

@lru_cache(maxsize=5000)
def point(n):
    """Input x=n/B. Evaluate exp(-x/256), square eight times, recur."""
    assert 0 <= n <= 128*B
    lo = hi = PREC
    for j in range(94, 0, -1):
        den = 256*j*B
        lo, hi = PREC - ((n*hi+den-1)//den), PREC - n*lo//den
    lo -= 1
    hi += 1
    for _ in range(8):
        lo, hi = lo*lo//PREC, -(-(hi*hi)//PREC)
    p = {}
    cl = ch = 0
    extra = ZERO
    for i in range(D):
        if i:
            den = i*B
            lo, hi = n*lo//den, -(-n*hi//den)
        cl += lo
        ch += hi
        if i in NEEDED:
            p[i] = compact(lo,hi)
        if i+1 in PEAKS:
            extra += PEAKS[i+1]*(1-compact(cl,ch))
    cdf = compact(cl,ch)
    consumed = I(n)*(cdf-p[D-1]) + D*(1-cdf)
    heat = H + (consumed+extra)/UNIT
    oxygen = f('.75')-consumed/(4*D)
    return heat, oxygen, cdf, p

def profiles(X, degree=4):
    """Enclose Taylor coefficients of H and O to order degree in X."""
    assert 0<=degree<=4
    hl,ol,cl,pl = point(X.lo)
    hr,orr,cr,pr = point(X.hi)
    hs,os = [I(hl.lo,hr.hi)],[I(orr.lo,ol.hi)]
    def pm(i):
        if i<0:
            return ZERO
        a,c = pl[i],pr[i]
        high = max(a.hi,c.hi)
        if X.lo<i*B<X.hi:
            high = max(high,point(i*B)[3][i].hi)
        return I(min(a.lo,c.lo),high)
    def diff(i,k):
        return sum((-1)**(k-j)*comb(k,j)*pm(i-j) for j in range(k+1))
    for n in range(1,degree+1):
        m = I(cr.lo,cl.hi) if n==1 else -diff(D-1,n-2)
        extra = sum(w*diff(i-1,n-1) for i,w in PEAKS.items())
        hs.append((m+extra)/(UNIT*factorial(n)))
        os.append(-m/(4*D*factorial(n)))
    return hs,os

def turns():
    """Check transversality on all boxes that can contain a pressure turn.

    H and O entries at indices 1 and 2 are Taylor coefficients in X.
    X >= 110 is handled analytically by monotonicity of every Poisson
    term in H_X and X H_X.  The endpoints of adjacent blocks cannot
    be contacts because their two required derivative signs conflict.
    """
    cuts = (0, 2, 6, 11, 19, 29, 41, 55, 70, 86, 110)
    low, high, slope = f('5.61'), f('7.61'), f('.1')
    count = 0
    for j, (a, bnd) in enumerate(zip(cuts, cuts[1:])):
        direction = 1 if j % 2 == 0 else -1
        for i in range(10*a, 10*bnd):
            X = I(i*B//10, (i+1)*B//10)
            h, o = profiles(X, 2)
            assert (X*h[1]).hi < f('.61').lo
            G = K*o[0]*h[1]
            if G.hi < low.lo or G.lo > high.hi:
                continue
            dG = K*(o[1]*h[1] + 2*o[0]*h[2])
            assert (direction*dG).lo > slope.hi, (i, str(G), str(dG))
            count += 1
    h, o = profiles(f(110), 1)
    assert (K*o[0]*h[1]).hi < B
    print('Phase cells 1100, candidate cells', count,
          'in 10 alternating blocks. G(110) < 1, X H_X < 0.61.', flush=True)

def coeffs(r0,j0,hs,os):
    """Use 2*k*O*r_x=(ru)^2, r*F=2*(J-u), J_x=F*r_x."""
    r,j = [r0],[j0]
    d = (j0*j0-4*A*b*hs[0]).sqrt()
    u = [2*b*hs[0]/(j0+d)]
    v,F = [],[]
    for n in range(len(hs)):
        if n:
            v1 = sum((A*u[i]-j[i])*u[n-i] for i in range(1,n))
            u.append((b*hs[n]-j[n]*u[0]+v1)/d)
        v.append(sum(r[i]*u[n-i] for i in range(n+1)))
        rest = sum(r[i]*F[n-i] for i in range(1,n+1))
        F.append((2*(j[n]-u[n])-rest)/r0)
        square = sum(v[i]*v[n-i] for i in range(n+1))
        rest = sum(os[i]*(n+1-i)*r[n+1-i] for i in range(1,n+1))
        r.append((square/(2*K)-rest)/((n+1)*os[0]))
        j.append(sum(F[i]*(n+1-i)*r[n+1-i] for i in range(n+1))/(n+1))
    return r,j

def propagate(X,s0,num):
    assert s0.lo==s0.hi and X.lo==X.hi and X.lo>0
    r,j = s0,inlet(s0)[1]
    cr,cj = f('.001'),f('.002')
    for i in range(num):
        left,right = X.lo*i//num,X.lo*(i+1)//num
        h = I(right-left)
        assert h.lo>0
        rr,jj = r.widen((cr*h).hi+1),j.widen((cj*h).hi+1)
        rc,jc = coeffs(rr,jj,*profiles(I(left,right),4))
        assert 0<rc[1].lo<=rc[1].hi<cr.lo
        assert 0<jc[1].lo<=jc[1].hi<cj.lo
        rt,jt = coeffs(r,j,*profiles(I(left),3))
        r,j = rc[5],jc[5]
        for n in range(4,-1,-1):
            r,j = rt[n]+h*r,jt[n]+h*j
    return r,j

def anchor(X,s0,sub=5):
    assert s0.lo>=f('1.225').hi
    if X.lo==X.hi==0:
        assert s0.lo==s0.hi==R.lo
        s,j,num = R,inlet(R)[1],0
    else:
        num = max(20,-(-X.hi*sub//B))
        r,j = propagate(X,s0,num)
        gap = R-r
        assert gap.lo>0, (str(X),str(gap*10**9))
        s = s0+gap/box(1,'1.043')
        assert s.hi<R.lo
        j += gap*box('.39','.55')
    h = profiles(X,0)[0][0]
    u = 2*b*h/(j+(j*j-4*A*b*h).sqrt())
    return s, 2*(j-u)/(R*R), num

def decimal(n):
    q,r = divmod(abs(n),B)
    return ('-' if n<0 else '')+str(q)+'.'+str(r).zfill(20)

def endpoints(x):
    return [decimal(x.lo),decimal(x.hi)]

def composition(X):
    hs,os = profiles(X,0)
    h,o = hs[0],os[0]
    released = (h-H)*5/2
    if X.lo>0:
        assert B//2 < o.lo <= o.hi < 3*B//4
        assert 0 < released.lo <= released.hi < B
    return [*endpoints(o),*endpoints(h),*endpoints(released)]

def table(name,cols,rows):
    with (OUT/name).open('w',encoding='utf-8',newline='') as stream:
        writer = csv.writer(stream,delimiter='\t',lineterminator='\n')
        writer.writerow(cols.split())
        writer.writerows(rows)

CHEM = ' Y_O_lo Y_O_hi H_lo H_hi heat_fraction_lo heat_fraction_hi'

def checks():
    rows = []
    for i,(x,c) in enumerate(TEST):
        X = f(x)
        s0 = f(c)-f('1e-9') if i else R
        s,p,n = anchor(X,s0)
        dp = p-TARGET
        assert ((1 if i%2 else -1)*dp).lo>f('.00011').hi
        rows.append([x,decimal(s0.lo),n,*endpoints(s),*endpoints(p),
                     *endpoints(dp*1000),*composition(X)])
        print('X',x,'s',s,'1000 dp',dp*1000,flush=True)
    table('oxi_checks.tsv','X s0 N s_lo s_hi p_lo p_hi scaled_dp_lo scaled_dp_hi'+CHEM,rows)

def boxes():
    return [(i,f(x).widen(B//10**5),f(s).widen(B//10**8))
            for i,(x,s) in enumerate(ROOTS,1)]

def roots():
    rows = []
    previous = R
    for i,X,S in boxes():
        assert S.hi<previous.lo
        previous = S
        assert f(TEST[i-1][0]).hi<X.lo<X.hi<f(TEST[i][0]).lo
        vals = []
        for side,x in [(-1,X.lo),(1,X.hi)]:
            # This estimate only picks a trial initial condition. The positive
            # gap, the pressure sign and containment are independently checked.
            hs,os = profiles(I(x),0)
            v = f('3.5')*TARGET*R*R/2
            u = (v*v+2*hs[0]).sqrt()-v
            guess = R*R*u*u/(2*K*os[0])
            predicted = f(ROOTS[i-1][1])-side*f('1e-5')*guess-f('1e-9')
            s0 = I(predicted.lo)
            s,p,n = anchor(I(x),s0)
            assert S.lo<s.lo<=s.hi<S.hi
            dp = p-TARGET
            assert (dp*(side if i%2 else -side)).lo>f('1e-9').hi, (i,side,str(dp*10**9))
            vals.extend([decimal(s0.lo),n,*endpoints(s),*endpoints(dp*10**9)])
        rows.append([i,*endpoints(X),*endpoints(S),*composition(X),*vals])
        print('Root bracket',i,X,S,flush=True)
    names = 'i X_lo X_hi s_lo s_hi'+CHEM
    for t in ('left','right'):
        names += f' s0_{t} N_{t} s_{t}_lo s_{t}_hi dp_{t}_lo_1e9 dp_{t}_hi_1e9'
    table('oxi_roots.tsv',names,rows)

def angular_rhs(state, hs, os, mu, with_second=False):
    """x derivatives in the state (r,J,delta J,eta,M,v_1), at fixed radius.

    alpha=r_x, z=b*H_x/(alpha*d) and dw=delta W. The x derivative
    of each expression is used to enclose the whole-step acceleration.
    """
    r, j, hj, eta, M, v = state
    d = (j*j-4*A*b*hs[0]).sqrt()
    u = 2*b*hs[0]/(j+d)
    W = j-u
    F = 2*W/r
    Y = 1+u/d
    alpha = (r*u)*(r*u)/(2*K*os[0])
    z = b*hs[1]/(alpha*d)
    dw = Y*hj+z*eta
    p = W*M+dw
    jx = alpha*F
    Mx = mu*v*alpha/(r*u)
    hx = 2*alpha*dw/r-W*Mx
    S = 2*eta/r-2*(F*eta+hj)/d-M
    ex = alpha*S
    vx = -alpha*(v+p)/r
    speed = alpha,jx,hx,ex,Mx,vx
    if not with_second:
        return 2*p/(R*R),speed
    ux = (b*hs[1]-u*jx)/d
    dx = jx-2*A*ux
    Wx = jx-ux
    Fx = (2*Wx-F*alpha)/r
    Yx = (ux-(Y-1)*dx)/d
    lam = alpha/r+ux/u
    ax = alpha*(2*lam-os[1]/os[0])
    zx = 2*b*hs[2]/(alpha*d)-z*(ax/alpha+dx/d)
    dwx = Yx*hj+Y*hx+zx*eta+z*ex
    px = Wx*M+W*Mx+dwx
    jxx = ax*F+alpha*Fx
    Mxx = mu*(ax*v+alpha*vx-lam*alpha*v)/(r*u)
    hxx = 2*((ax-alpha*alpha/r)*dw+alpha*dwx)/r-Wx*Mx-W*Mxx
    Sx = 2*(ex-alpha*eta/r)/r-2*(Fx*eta+F*ex+hx-(F*eta+hj)*dx/d)/d-Mx
    exx = ax*S+alpha*Sx
    vxx = -((ax-alpha*alpha/r)*(v+p)+alpha*(vx+px))/r
    return speed,(ax,jxx,hxx,exx,Mxx,vxx)

def angular_enclosure(X,s,mu,N):
    """Bound the physical response conditional on the specified exit."""
    up,j = inlet(s)
    d = (j*j-4*A*b*H).sqrt()
    u = 2*b*H/(j+d)
    state = s,j,-2*(up-u)/s,f(1),f(0),(up-u)/s
    bounds = (f('.001'),f('.002'),mu/500,f('.08'),mu/1000,f('.06'))
    for i in range(N):
        left = X.lo*i//N
        right = I(X.lo*(i+1)//N) if i+1 < N else X
        h = right-I(left)
        assert h.lo>0
        tube = tuple(y.widen((c*h).hi+1) for y,c in zip(state,bounds))
        speed,acc = angular_rhs(tube,*profiles(I(left,right.hi),2),mu,True)
        assert all(max(abs(a.lo),abs(a.hi)) < z.lo for a,z in zip(speed,bounds)), (str(mu),i,list(map(str,speed)))
        start = angular_rhs(state,*profiles(I(left),1),mu)[1]
        state = tuple(y+h*(v+h*a/2) for y,v,a in zip(state,start,acc))
    # For the certified root, r(X;s)=R. Use this exact exit constraint.
    assert state[0].lo <= R.lo <= R.hi <= state[0].hi
    return angular_rhs((R,)+state[1:],*profiles(X,1),mu)[0]

def angular_checks():
    """Exclude cap and shell resonances at the eleven roots of P=2.331."""
    tests = {2:(1994,1996,44), 4:(895,897,29), 6:(338,340,17),
             8:(140,141,11), 10:(66,67,7)}
    rows = []
    for i,X,s in boxes():
        if i not in tests:
            continue
        lo,hi,degree = tests[i]
        assert degree*(degree+1)<lo<hi<(degree+1)*(degree+2)
        sign,margin = gap(lo,hi)
        assert margin.lo > f('.0014').hi
        steps = max(64,6*X.hi//B)
        a = angular_enclosure(X,s,f(lo),steps)
        bnd = angular_enclosure(X,s,f(hi),steps)
        assert a.lo>f('.0005').hi and bnd.hi < -f('.0005').hi
        print('Angular',i,(lo,hi),a,bnd,'wall sign',sign,'margin',margin,
              'max shell degree below',degree,'steps',steps,flush=True)
        rows.append((i,lo,hi,degree,steps,*endpoints(a),*endpoints(bnd),
                     sign,decimal(margin.lo)))
    assert [r[0] for r in rows] == sorted(tests)
    table('oxi_angular.tsv',
          'i mu_lo mu_hi l_below N response_left_lo response_left_hi '
          'response_right_lo response_right_hi wall_sign abs_wall_lower',rows)

if __name__=='__main__':
    OUT.mkdir(exist_ok=True)
    turns()
    checks()
    roots()
    print('Verified 12 pressure signs and 11 disjoint root boxes.')
    angular_checks()
    print('All 11 roots at 2.331 are nonresonant on the axisymmetric cap and sphere.')
