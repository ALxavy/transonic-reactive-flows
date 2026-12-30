"""Full radial half-plane test for all smooth nonnegative age laws.

Only boxmath.py and the Python standard library are needed. Run with
assertions enabled. The free coordinates in the comparison are normalized
radius and cumulative release. No particular law is sampled.
"""
import csv
from pathlib import Path
from math import factorial
from functools import lru_cache
from boxmath import I, B, A, R, H, b, inlet, frac as f, box, ceildiv

DATA = Path(__file__).resolve().parent/'data'
# Endpoints (thousandths), number of shock intervals, radius cells,
# vertical comparison cells, energy subintervals for coefficient ranges.
BLOCKS = [(1000,1010,4,140,24,14), (1010,1025,3,120,24,12),
          (1025,1050,3,96,18,10), (1050,1100,4,72,14,8),
          (1100,1250,6,40,10,6)]
CAP = f(25,8)
one, zero = f(1), f(0)

def hi(x): return I(x.hi)
def lo(x): return I(x.lo)
def hull(x,y): return I(min(x.lo,y.lo),max(x.hi,y.hi))
def sq(a): return a*a
def mag(x): return max(x.hi,-x.lo)

def display(x):
    n = x.hi
    return ('-' if n < 0 else '')+f'{abs(n)//B}.{abs(n)%B:020d}'

def gas(j,h):
    d = (j*j-4*A*b*h).sqrt()
    u = 2*b*h/(j+d)
    C = f('.4')*(h-u*u/2)
    c = C.sqrt()
    return d,u,C,c,u/c

def start(s):
    U,j = inlet(s)
    _,u,C,_,m = gas(j,H)
    cm = (9-U*U)/5
    uv = 2*(1+cm/(U*U))/f('2.4')
    root = (2*m).sqrt()
    D = root*(1-m)*(f(5,3)+uv/m)
    w2 = root*(1+m)*(uv/m-f(5,3))
    w3 = -1/U-(uv-1)/u+f(5,3)*u/C
    assert min(D.lo,w2.lo,w3.lo) > 0
    return [j,one,2*(j-U)/s],[D,w2,w3,1/U]

def geometry(s,n):
    """Enclose J, eta, beta without ever prescribing H as a function of r."""
    x,ini = start(s)
    D = ini[0]
    Dp = I(D.lo,(f('1.043')*D).hi)
    dr = (R-s)/n
    all_H = box('4.5','4.9')
    cells = []
    for i in range(n):
        r = I((lo(s)+(R-lo(s))*i/n).lo,
              (hi(s)+(R-hi(s))*(i+1)/n).hi)
        v = [a.widen(w*dr.hi+1) for a,w in zip(x,(8,2,6))]
        for it in range(3):
            j,eta,beta = v
            d,u = gas(j,all_H)[:2]
            F = 2*(j-u)/r
            rhs = [F,-beta*eta/d,(2*b*u*beta/r+beta*beta)/d-F/r]
            if not it:
                assert all(mag(a) < w*B for a,w in zip(rhs,(8,2,6)))
            inc = [a*dr for a in rhs]
            v = [a+I(min(0,q.lo),max(0,q.hi)) for a,q in zip(x,inc)]
        x = [a+q for a,q in zip(x,inc)]
        cells.append((r,v))
    return cells,ini,Dp,x

def mats(r,state,Dp,Ui,Hbox):
    """P and Q multiply dr and de. The fifth column acts on a constant 1."""
    j,eta,beta = state
    d,u,C,c,m = gas(j,Hbox)
    assert m.hi < f('.66').lo and C.lo > f('1.64').hi
    den = 1-m*m
    rm = (2*m).sqrt()
    F = 2*(j-u)/r
    p = eta*(F-beta)
    p12 = (1-f('.2')*m*m)/(r*den)
    p13 = 2*rm*u/(r*den)
    fm = 1/(2*rm*C*m*(1-m))
    fp = 1/(2*rm*C*m*(1+m))
    b1 = (2/m).sqrt()/(r*r*(1-m))
    b2 = (2/m).sqrt()/(r*r*(1+m))
    S2 = 2*rm*(1-f('.4')*m)*p/(c*den)-p12*Dp
    S3 = f('.4')*p/(C*(1-m))
    S4 = (eta-Dp*m/(2*rm))/(u*u*(1-m))
    assert min(S2.lo,S3.lo,S4.lo) > 0
    P = [[zero,p12,p13,zero,zero],[p12,zero,p13,zero,S2],
         [zero,zero,zero,zero,S3],[fm,fp,zero,zero,S4]]
    def hot(sig):
        z = sig*m
        od = f('.1')*(1-f('.8')*z+f('.6')*m*m)/(C*den)
        diag = f('.08')*m/(C*(1-m)) if sig < 0 else zero
        w1,w2 = (diag,od) if sig < 0 else (od,diag)
        return [w1,w2,f('.4')*rm*m*m/(c*den),
                f('.8')*m*m*rm*(1-f('.4')*z)/(r*den),
                f('.4')*rm*Ui/(c*(1+z))+(od*Dp if sig > 0 else zero)]
    qm = f('.04')*rm/(C*c*(1-m))
    qp = f('.04')*rm/(C*c*(1+m))
    Q = [hot(-1),hot(1),
         [qm,qp,zero,f('.32')*m*m*m/(r*c*den),qm*Dp],[zero]*5]
    a = 1/u+1/(c-u)
    a2 = 2/(c*den)
    Bcrit = f(128,175)*(Hbox+u*u/2)*(F-beta)/d
    return P,Q,[S2,S3,S4,a,a2,b1,b2,1/(2*rm*c),Bcrit,fm,fp,d]

def mmax(M,N):
    if M is None: return N
    if N is None: return M
    return [[hull(a,b) for a,b in zip(x,y)] for x,y in zip(M,N)]

def coeff(r,st,Dp,Ui,nh):
    P = Q = D = None
    for k in range(nh):
        hh = I(f(45*nh+4*k,10*nh).lo,f(45*nh+4*(k+1),10*nh).hi)
        x,y,z = mats(r,st,Dp,Ui,hh)
        P,Q,D = mmax(P,x),mmax(Q,y),mmax(D,[z])
    return P,Q,D[0]

def raw(M,d):
    """Upper endpoints of a nonnegative matrix times a step, as integers."""
    assert all(a.lo >= 0 for row in M for a in row)
    return [[(i,ceildiv(a.hi*d.hi,B)) for i,a in enumerate(row) if a.hi]
            for row in M]

def solve(p,q,left,down):
    # Only the two upper inequalities are needed for the proof.
    # The iterates are trial vectors until both inequalities pass.
    z = [max(a,b) for a,b in zip(left,down)]
    def image(M,w):
        return [a+ceildiv(sum(c*z[k] for k,c in row),B)
                for row,a in zip(M,w)]+[B]
    for it in range(20):
        nz = [max(a,b) for a,b in zip(image(p,left),image(q,down))]
        if all(a <= b for a,b in zip(nz,z)):
            return z
        z = [a+100 if it >= 8 else a for a in nz]
        z[-1] = B
    raise ValueError('No comparison vertex found.')

def env(s,n,ne,nh):
    cells,ini,Dp,last = geometry(s,n)
    dr,dh = (R-s)/n,f(2,5*ne)
    _,w2,w3,Ui = ini
    data = [coeff(r,v,Dp,Ui,nh) for r,v in cells]
    path = []
    cum2,cum3 = w2.hi,w3.hi
    old = None
    for i in range(n+1):
        pp = data[i-1][0] if i else [[zero]*5]*4
        Q = mmax(data[i-1][1] if i else None,data[i][1] if i < n else None)
        p = raw(pp,dr)
        q = raw(Q,dh)
        row = []
        for j in range(ne+1):
            if i == 0 and j == 0:
                z = [0,w2.hi,w3.hi,0,B]
            else:
                z = solve(p if i else [[]]*4,q if j else [[]]*4,
                          old[j] if i else [0]*5,row[-1] if j else [0]*5)
            row.append(z)
        old = row
        # Nondecreasing in e, so only the top row is needed later.
        path.append([I(a) for a in z])
        # Round the two subtracted contributions downwards.
        cum2 += pp[1][4].hi*dr.hi//B
        cum3 += pp[2][4].hi*dr.hi//B
    zend = path[-1]
    resid = [zend[1]-I(cum2),zend[2]-I(cum3)]
    assert min(x.lo for x in resid) >= 0
    end = coeff(R,last,Dp,Ui,nh)[2]
    return ini,path,resid,[v[2] for v in data],end

GRID = 256
assert (2**20)*factorial(20) > B

@lru_cache(maxsize=None)
def lattice(k):
    # Taylor polynomials at k/(128*GRID), then seven exact angle doublings.
    a = f(k,GRID*128)
    assert 0 <= a.lo <= a.hi <= B//2
    t = a*a
    s = c = one
    for j in range(9,0,-1):
        s = 1-t*s/(2*j*(2*j+1))
        c = 1-t*c/(2*j*(2*j-1))
    s,c = (s*a).widen(1),c.widen(1)
    for _ in range(7):
        s,c = 2*s*c,c*c-s*s
    return s,c

unit = I(-B,B)
def trig(z):
    # Linear interpolation between enclosing grid points has error <= h^2/8.
    if z.hi-z.lo >= 3*B:
        return unit,unit
    a,b = z.lo*GRID//B,ceildiv(z.hi*GRID,B)
    l,h = lattice(a),lattice(b)
    r = ceildiv(B*(b-a)**2,8*GRID**2)
    def merge(x,y):
        return I(max(-B,min(x.lo,y.lo)-r),min(B,max(x.hi,y.hi)+r))
    return merge(l[0],h[0]),merge(l[1],h[1])

def frequencies(s,n,ne,nh):
    ini,path,resid,geo,ex = env(s,n,ne,nh)
    D,w2,w3,Ui = ini
    ell = R-s
    z = path[-1]
    B1,B2,K = ex[5:8]
    crit = ex[8]*ell
    dc = lo(D)*lo(B1)
    bare = -dc+z[0]*B1+z[1]*B2
    assert crit.hi < f('1.78').lo and bare.hi < f('-.366').lo
    # Low frequencies, 0 <= Omega <= 1/4.
    data = []
    t2 = ta = U4 = zero
    for i in range(n-1,-1,-1):
        S2,S3,S4,a,a2 = geo[i][:5]
        da,d2 = ta+a/n,t2+a2/n
        ta1,t21 = hull(ta,da),hull(t2,d2)
        coslow = 1-sq(ta1/f(4))/2
        assert coslow.lo > 0
        fm,fp = geo[i][9:11]
        U4 += fm*path[i+1][0]+fp*path[i+1][1]-S4*f('.82')*coslow
        data.append((ta1,t21,box('.98',1)*S2,box('.9',1)*S3))
        ta,t2 = da,d2
    low = bare+CAP*U4/n
    def center(x,y2,y3):
        xx = x*x*K*K
        return -dc+(B1*B1+xx).sqrt()*z[0]+(B2*B2+xx).sqrt()*y2+x*y3
    high = center(CAP/14,z[1],z[2]+Ui)
    assert low.hi < f('-2.82').lo and high.hi < f('-.114').lo
    def middle(om):
        x = CAP/om
        a0 = center(x,*resid)
        def evalcost(TA,T2,dw2,dw3):
            s2,c2 = trig(om*T2)
            sa = trig(om*TA)[0]
            return (B2*c2-x*K*s2)*dw2-x*sa*dw3
        c0 = evalcost(ta,t2,box('.98',1)*w2,box('.9',1)*w3+Ui)
        ci = sum(evalcost(*item) for item in data)
        return a0+c0+ell*ci/n
    stack = [(f(1,4),f(14))]
    worst = None
    count = 0
    while stack:
        l,h = stack.pop()
        om = hull(l,h)
        value = middle(om)
        if value.hi > f('-.04').lo:
            assert (h-l).lo > f(1,128).hi
            y = (l+h)/2
            stack.extend([(l,y),(y,h)])
        else:
            count += 1
            if worst is None or value.hi > worst.hi:
                worst = hi(value)
                peak = om
    assert worst.hi < f('-.044').lo
    return [count,crit,bare,low,worst,high,lo(peak),hi(peak),*z[:4],*resid]

def main():
    # Short numerical inequalities in the normalization.
    m,C,heat = f('.66'), f('1.64'), f('.4')
    assert (1/(1-heat*f('.08')*m/(C*(1-m)))).hi < f('1.043').lo
    assert (1-heat*f('.08')*m/C).lo > f('.98').hi
    assert (1-heat*f('.4')/C).lo > f('.9').hi
    assert (1-heat*f('.4')/(C*(1-m*m))).lo > f('.82').hi
    dmin = gas(inlet(R)[1],H+heat)[0]
    assert dmin.lo > f('1.18').hi
    assert (f(128,175)*5/dmin).hi < CAP.lo
    results = []
    for a,b0,k,n,ne,nh in BLOCKS:
        ends = [f(a*k+i*(b0-a),1000*k) for i in range(k+1)]
        for x,y in zip(ends,ends[1:]):
            s = hull(x,y)
            count,*values = frequencies(s,n,ne,nh)
            print(str(s),count,'bands, upper bounds',
                  *(display(v) for v in values[:5]),flush=True)
            results.append([display(lo(s)),display(hi(s)),n,ne,nh,count]
                           +[display(v) for v in values])
    DATA.mkdir(exist_ok=True)
    with (DATA/'agefull.tsv').open('w',encoding='ascii',newline='') as file:
        out = csv.writer(file,delimiter='\t',lineterminator='\n')
        out.writerow(('s_lo s_hi nr ne nh bands threshold_hi bare_hi low_hi '
                      'mid_hi high_hi peak_lo peak_hi z1 z2 z3 z4 res2 res3').split())
        out.writerows(results)

if __name__ == '__main__':
    main()
