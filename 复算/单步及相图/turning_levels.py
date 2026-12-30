"""Certified phase, radius and pressure boxes for both 88-step chains.

Run python turning_levels.py from any directory, assertions enabled.
Inputs in CENTERS were chosen by floating-point integration. No numerical
approximation or pre-existing TSV is trusted by this verification.
Integer interval endpoints denote multiples of 1e-20. See turns.tex for
the analytical bounds on the variations and on the number of turns.
"""
from boxmath import I, B, A, b, R, H, frac as f, inlet, box, ceildiv
import many_example as age
import oxi_check as oxy

CENTERS = (
    (('0.9904635629','1.24981544028443'),
     ('3.5541277631','1.24933697583775'),
     ('8.0010728666','1.24850513524292'),
     ('14.4187901303','1.24729907772711'),
     ('23.9554159107','1.24549767750942'),
     ('34.5821088089','1.24347453068486'),
     ('48.4108278484','1.24081939148729'),
     ('62.1183468739','1.23816088795478'),
     ('75.7932704239','1.23548040176955'),
     ('98.4980320149','1.23094139097938')),
    (('1.1965667588','1.24980617947678'),
     ('3.0845729736','1.24949808351204'),
     ('7.8824951652','1.24870313658121'),
     ('14.5101008872','1.24757197012088'),
     ('23.7463911356','1.24593199889738'),
     ('34.5121629952','1.24391326629031'),
     ('47.8878750027','1.24123301302668'),
     ('61.9718656393','1.23816864282015'),
     ('78.3285763007','1.23425417278882'),
     ('94.9914738472','1.22986678306768'))
)
# Indices in order of increasing pressure. 'F' denotes the outlet limit.
ORDERS = (('m5','m3','m2','m4','m1','F','M1','M2','M3','M5','M4'),
          ('m5','m4','m3','m2','F','m1','M1','M2','M3','M4','M5'))
HALF = f('0.0000005')
GAP = f('1e-11')
ZERO = f(0)

def magnitude(y):
    return max(abs(y.lo), abs(y.hi))

def prod(a, c, n):
    return sum(a[i]*c[n-i] for i in range(n+1))

def beta_coeffs(r, j, hs, z0, order, ox):
    """Taylor coefficients z of beta from r*d*z_x=f*(sigma*d*F+2*T*z+l*r*z^2).

    Reconstruct speed from A*u^2-J*u+b*H=0 using the smaller root.
    All arrays contain coefficients, including the factorial divisor.
    """
    assert len(r) > order and len(hs) >= order
    d0 = (j[0]*j[0]-4*A*b*hs[0]).sqrt()
    u = [2*b*hs[0]/(j[0]+d0)]
    z, zz, d, T, F, rd, g, rx = [z0],[],[],[],[],[],[],[]
    for n in range(order):
        if n:
            middle = sum((A*u[i]-j[i])*u[n-i] for i in range(1,n))
            u.append((b*hs[n]-j[n]*u[0]+middle)/d0)
        d.append(j[n]-2*A*u[n])
        W = j[n]-u[n]
        F.append((2*W-sum(r[i]*F[n-i] for i in range(1,n+1)))/r[0])
        T.append(u[n]-2*W if ox else b*u[n])
        rd.append(prod(r,d,n))
        zz.append(prod(z,z,n))
        g.append((1 if ox else -1)*prod(d,F,n)+2*prod(T,z,n)
                 +(2 if ox else 1)*prod(r,zz,n))
        rx.append((n+1)*r[n+1])
        rest = sum(rd[i]*(n+1-i)*z[n+1-i] for i in range(1,n+1))
        z.append((prod(rx,g,n)-rest)/((n+1)*rd[0]))
    return z

def coefficients(x, state, order, ox):
    radius, flux, beta = state
    if ox:
        h, oxygen = oxy.profiles(x,order-1)
        r, j = oxy.coeffs(radius,flux,h,oxygen)
    else:
        h = age.profiles(x,order-1)
        r, j = age.coefficients(radius,flux,h,order)
    return r, j, beta_coeffs(r,j,h,beta,order,ox)

def march(X,s0,N,ox):
    assert X.lo == X.hi and s0.lo == s0.hi and X.lo > 0
    assert f('1.225').hi <= s0.lo < R.lo
    up, j = inlet(s0)
    state = (s0,j,2*(j-up)/s0)
    bounds = (f('.001'),f('.002'),f('.002'))
    for i in range(N):
        l, t = X.lo*i//N, X.lo*(i+1)//N
        h = I(t-l)
        assert h.lo > 0
        tube = tuple(y.widen((c*h).hi+1) for c,y in zip(bounds,state))
        high = coefficients(I(l,t),tube,5,ox)
        assert all(magnitude(a[1]) < c.lo for a,c in zip(high,bounds))
        assert high[0][1].lo > 0 and high[1][1].lo > 0
        start = coefficients(I(l),state,4,ox)
        new = []
        for a,c in zip(start,high):
            val = c[5]
            for k in range(4,-1,-1):
                val = a[k]+h*val
            new.append(val)
        state = tuple(new)
    r,j,z = state
    dr = R-r
    assert dr.lo>0, (str(X),str(dr*10**12))
    # Compare at fixed phase. beta_s/r_s=E for the same phase variable.
    if ox:
        eta, br, E = box(1,'1.043'),box('.39','.55'),box('-2.7','2.7')
    else:
        eta, br, E = box('.989',1),box('.31','.48'),box('-4.47','10.4')
    s = s0+dr/eta
    assert s.hi < R.lo
    return s,j+br*dr,z+E*dr,dr

def exit_data(X,j,z,ox):
    if ox:
        hs,os = oxy.profiles(X,1)
        rate,clock = oxy.K*os[0]*hs[1],oxy.K*os[0]
    else:
        hs = age.profiles(X,1)
        rate,clock = age.K*hs[1],f(age.K)
    h = hs[0]
    d = (j*j-4*A*b*h).sqrt()
    u = 2*b*h/(j+d)
    W = j-u
    gamma = (h+u*u/2)*(2*W/R-z)
    if ox:
        gamma = gamma*R*R*u/2
    return 2*W/(R*R),gamma,rate,2*b*(gamma-rate)/(clock*R*R*d)

def compact(y,places):
    """Nearest grid center of the interval and its verified error."""
    unit = B//10**places
    n = (y.lo+y.hi+unit)//(2*unit)
    assert n*unit-unit < y.lo <= y.hi < n*unit+unit
    return str(n//10**places)+'.'+str(n%10**places).zfill(places)

def certify(ox,i,x,sc):
    center = f(x)
    s0 = f(sc)-GAP
    N = max(48,ceildiv(12*center.hi,B))
    s,j,z,dr = march(center,s0,N,ox)
    p0 = exit_data(center,j,z,ox)[0]
    X = center.widen(HALF.hi)
    # From s_X=-f/eta, J_X=f(F-beta), beta_X=f(L-E), on both short layers.
    S = s.widen((f('.00033')*HALF).hi)
    J = j.widen((f('.001')*HALF).hi)
    Z = z.widen((f('.004')*HALF).hi)
    assert S.lo > f('1.225').hi and S.hi < R.lo
    _,gamma,rate,slope = exit_data(X,J,Z,ox)
    sign = 1 if i%2 else -1
    left = exit_data(I(X.lo),J,Z,ox)[2]
    right = exit_data(I(X.hi),J,Z,ox)[2]
    d1,d2 = sign*(gamma-left),sign*(right-gamma)
    assert min(d1.lo,d2.lo)>f('2.7e-7').hi, (i,str(d1*10**8),str(d2*10**8))
    assert magnitude(slope)<f('5e-10').lo
    pr = p0.widen((I(magnitude(slope))*HALF).hi)
    label = ('M' if i%2 else 'm')+str((i+1)//2)
    short = [compact(y,k) for y,k in zip((X,S,pr),(6,9,9))]
    name = 'oxygen' if ox else 'age'
    print(name,label,*short,'N',N,'margin*1e8',min(d1.lo,d2.lo)*10**8//B,flush=True)
    row = [name,i,label,*short,age.decimal(center.lo),age.decimal(s0.lo),N]
    for y in (X,S,pr,dr,s,j,z,p0,J,Z,gamma,left,right,d1,d2,slope):
        row.extend(age.endpoints(y))
    return row,(X,S,pr),label

def test_tail(ox):
    if ox:
        X = f(110)
        s,p,N = oxy.anchor(X,f(oxy.TEST[-1][1])-f('1e-9'))
    else:
        X = f(126)
        s,p,N = age.anchor(X,f(age.TEST_S[-1])-f('5e-9'),6)
    assert f('1.225').hi<s.lo<s.hi<R.lo
    assert p.lo>f('2.34').hi
    return X,s,p

def isentrope(v,e):
    t=e-v*v/2
    return t*t*t*t*t*v*v

def tail_pressure(r,j,e):
    d=(j*j-4*A*b*e).sqrt()
    u=2*b*e/(j+d)
    assert u.lo>0 and u.hi < f('.87').lo
    rhs=isentrope(u,e)*r*r*r*r
    def val(n):
        return isentrope(I(n),e)*R*R*R*R
    assert val(0).hi < rhs.lo <= rhs.hi < val(B).lo
    def bound(up):
        l,h=0,B
        while h-l>1:
            n=(l+h)//2
            y=val(n)
            if (y.lo<=rhs.hi if up else y.hi<rhs.lo):
                l=n
            else:
                h=n
        return h if up else l
    v=I(bound(False),bound(True))
    return 2*b*(e-v*v/2)/(R*R*v)

def inlet_level(ox):
    X=f(128)
    net=oxy if ox else age
    r,j=net.propagate(X,f(1),1024)
    assert r.hi<R.lo
    Hx=net.profiles(X,0)[0]
    e=Hx[0] if ox else Hx
    p1=tail_pressure(r,j,f('4.9'))
    p2=tail_pressure(r,j,e)
    return r,j,e,I(p1.lo,p2.hi)

MERGED = ('am5 om5 om4 om3 am3 am2 om2 am4 am1 F om1 oM1 '
          'aM1 aM2 oM2 aM3 oM3 aM5 oM4 aM4 oM5 oB aB').split()

def diagram(chains,rows):
    # B=P(1) is an excluded endpoint, F=P(R) is common to both laws.
    merged = {'F':age.frozen()}
    for ox,levels in enumerate(chains):
        r,j,e,p = inlet_level(ox)
        print('X=128',('oxygen' if ox else 'age'),r,j,e,'P(1)',p,flush=True)
        low,high = ('3.62808','3.62809') if ox else ('3.62976','3.62977')
        assert f(low).hi < p.lo <= p.hi < f(high).lo
        for rec in rows[10*ox:10*(ox+1)]:
            for y in (r,j,e,p):
                rec.extend(age.endpoints(y))
        levels['B'] = p
        for name,y in levels.items():
            if name!='F':
                merged['ao'[ox]+name]=y
    assert len(MERGED)==len(merged)==23 and set(MERGED)==set(merged)
    assert all(merged[a].hi < merged[c].lo for a,c in zip(MERGED,MERGED[1:]))
    by_label = {}
    for index,key in enumerate(MERGED,1):
        pairs = []
        for t in (2*index,2*index+1):
            counts = []
            for kind in 'ao':
                def pos(name):
                    tag = 'F' if name=='F' else kind+name
                    return 2*(1+MERGED.index(tag))
                # Count open arcs and individual interior endpoints.
                heights=[pos('F')]
                for i in range(1,6):
                    heights += [pos('M'+str(i)),pos('m'+str(i))]
                heights.append(pos('B'))
                n=sum(min(a,c)<t<max(a,c) for a,c in zip(heights,heights[1:]))
                n+=sum(y==t for y in heights[1:-1])
                formula = int(heights[0]<t<heights[-1])
                for i in range(1,6):
                    l,h=pos('m'+str(i)),pos('M'+str(i))
                    formula+=2*(l<t<h)+(l==t)+(t==h)
                assert n==formula
                counts.append(n)
            pairs.append(counts)
        print(index,key,*pairs)
        by_label[key]=[index,*pairs[0],*pairs[1]]
    for rec in rows:
        rec.extend(by_label[rec[0][0]+rec[2]])

def run():
    assert __debug__
    rows,chains = [],[]
    for ox in (False,True):
        prev_x,prev_s,levels = ZERO,R,{'F':age.frozen()}
        for i,(x,s) in enumerate(CENTERS[ox],1):
            row,(X,S,P),label = certify(ox,i,x,s)
            assert prev_x.hi<X.lo and S.hi<prev_s.lo
            prev_x,prev_s = X,S
            assert label not in levels
            levels[label] = P
            rows.append(row)
        xt,st,pt = test_tail(ox)
        assert prev_x.hi<xt.lo and st.hi<prev_s.lo
        order = ORDERS[ox]
        assert len(levels)==len(order)==11 and set(order)==set(levels)
        assert all(levels[a].hi < levels[c].lo for a,c in zip(order,order[1:]))
        assert levels[order[-1]].hi<f('2.34').lo<pt.lo
        chains.append(levels)
        print(' < '.join(order),' < 2.34 < P('+str(xt.lo//B)+')',flush=True)
    assert chains[0]['F'].hi<chains[1]['m1'].lo
    assert chains[1]['M1'].hi<chains[0]['M1'].lo
    def inside(a,y,c):
        assert f(a).hi < y.lo <= y.hi < f(c).lo
    inside('2.33112120779',chains[0]['M1'],'2.33112120781')
    inside('2.33088398864',chains[1]['m1'],'2.33088398866')
    inside('2.33111968802',chains[1]['M1'],'2.33111968804')
    inside('.00023569936',chains[1]['M1']-chains[1]['m1'],'.00023569939')
    cols='network index level X_display s_display P_display X_center s_trial N'
    for name in ('X','s','P','gap','s_center','J_center','beta_center','P_center',
                 'J','beta','Gamma','rate_left','rate_right','margin_left',
                 'margin_right','dP_dX'):
        cols+=' '+name+'_lo '+name+'_hi'
    diagram(chains,rows)
    for name in ('r_128','J_128','H_128','P_inlet'):
        cols+=' '+name+'_lo '+name+'_hi'
    cols+=' merged_rank age_at oxygen_at age_above oxygen_above'
    assert all(len(r)==len(cols.split()) for r in rows)
    age.OUT.mkdir(exist_ok=True)
    age.write_table('turning_levels.tsv',cols,rows)
    print('Verified 20 turns, two complete orderings and strict nesting.')
if __name__=='__main__':
    run()

