"""Uniform radial Evans test up to the full pipe length, five mechanisms.

Run python tube_chains.py in the same directory as radial_modes.py.
The earlier calculation in radial_modes.py treats 1.225 <= s < R.
This script covers 1 <= s <= 1.225. It propagates a real comparison
center and tests every cell, including the unbounded phase tail.
Integer enclosures throughout. No sampled complex frequencies.
"""
import csv
from pathlib import Path
from functools import lru_cache
from boxmath import B, I, frac as f, R, H, b, inlet, ceildiv
from radial_modes import (
    chain, shared, ser, par, mixture, coeff, gas, start, absup, pos,
    upper, upper_text, one, zero, c4, dot,
)

DATA = Path(__file__).resolve().parent / 'data'
RULES = {
    'chain': (chain, 3600, 0),
    'shared': (shared, 2900, 1),
    'ser': (ser, 120, 0),
    'par': (par, 120, 0),
    'mixture': (mixture, 90, 1),
}
# Upper endpoint in thousandths, number of s cells, phase steps, tail steps.
AGE = ((1010, 4, 512, 384), (1025, 3, 512, 384),
       (1050, 4, 448, 320), (1100, 5, 384, 320), (1225, 5, 384, 256))
EXPOSURE = ((1010, 10, 1792, 704), (1025, 10, 1408, 544),
            (1050, 10, 1024, 480), (1100, 10, 1024, 384),
            (1150, 5, 768, 320), (1225, 5, 768, 256))
FIVE = ((1025, 10, 1024, 480), (1050, 8, 768, 384),
        (1100, 10, 640, 320), (1150, 5, 512, 256), (1225, 5, 512, 256))

def lower(x):
    return I(x.lo)

@lru_cache(maxsize=4000)
def phase_data(name, i, n):
    fn, clock, density = RULES[name]
    xcap = f(128 if clock > 1000 else 8)
    return fn(I((i*xcap.lo)//n, ceildiv((i+1)*xcap.hi, n)))

def radial_tube(name, s, n, nt):
    fn, clock, density = RULES[name]
    large = clock > 1000
    xcap = f(128 if large else 8)
    limit = f('1.05') if large else f('2.5')
    dt = xcap/(n*clock)
    j, initial, z, dminus = start(s, *fn(zero), clock, density)
    U = inlet(s)[0]
    u = gas(s,j,H,zero)[1]
    x = [2*(u-U)/s, initial[3]]             # Phi, nu_0
    r = s
    worst = slope = None
    Hcap, hcap, _, Ocap = fn(xcap)
    small = f('.01')
    for i in range(n+nt):
        if i < n:
            E,h,hx,O = phase_data(name,i,n)
            drcap = dt*limit
        else:
            if i == n:
                drtail = upper((R-lower(r))/nt)
                assert drtail.lo > 0
            elapsed = drtail*(i-n)
            E = I(Hcap.lo, f('4.9').hi)
            Omin = f('.5' if large else '.25')
            O = I(Omin.lo, Ocap.hi) if density else one
            # x >= xcap + (2000 or 30)*(r-r_cap). The small mechanisms
            # have -h_x/h >= .90 for x >= 8, the chains >= .32 for x >= 128.
            ratio = one/(1+(80 if large else 3)*elapsed)
            for _ in range(3):
                ratio = ratio*ratio
            h = I(0, (hcap*ratio).hi)
            hx = -2*h if density else zero
            drcap = drtail
        rr = I(r.lo,r.hi+drcap.hi+1)
        jj = I(j.lo,j.hi+7*drcap.hi+1)
        speed,W,_,M,D,K,b0,Ft = coeff(rr,jj,E,h,hx,O,clock,density)
        assert 0 < speed.lo and speed.hi < limit.lo
        assert W.lo > 0 and (2*W/rr).hi < 7*B
        dr = dt*speed if i < n else drtail
        r = r+dr
        j = j+dr*(2*W/rr)
        d,u,C,c,rho = gas(rr,jj,E,zero)[:5]
        alpha = (1+density)*(rho if density else one)
        static = [[2*(1+u/d)/rr, -2*b*h/(rr*d)],
                  [alpha/(u*d), -alpha*b*h/(u*u*d)]]
        wide = [v.widen(B//2) for v in x]
        for k in range(3):
            dx = [dr*dot(row,wide) for row in static]
            if not k:
                assert all(absup(m).hi < B//2 for m in dx)
            wide = [v+I(min(0,m.lo),max(0,m.hi)) for v,m in zip(x,dx)]
        x = [v+m for v,m in zip(x,dx)]
        phi, nu = wide
        if rr.lo <= R.hi <= rr.hi:
            static_slope = rho*u*((1+u/d)*phi-b*h*nu/d)
            if slope is None or static_slope.hi > slope.hi:
                slope = upper(static_slope)
        mach = u/c
        T = [rho*u*(1+c4*mach)/(1-mach),
             rho*u*(1-c4*mach)/(1+mach), c4*rho*u/C]
        X0 = [v*phi for v in T]
        delta = D[2]
        Z03 = X0[2]+b0[2]*h*nu
        src = [D[k]*X0[k] for k in range(3)] + [
            delta*nu,zero,-delta*dot(K,X0)+Ft[2]*Z03]
        # The real center satisfies d_c' = M_11*d_c.
        grad = dr*M[0][0]
        assert absup(grad).hi < B//2
        growth = I((1+grad).lo,(1/(1-grad)).hi)
        dc = dminus*I(min(B,growth.lo),max(B,growth.hi))
        dminus = dminus*growth
        assert dc.hi < 0
        forcing = [absup(t+row[0]*dc) for t,row in zip(src,M)]
        forcing[0] = zero
        T = [[pos(a) if ii == jj else absup(a) for jj,a in enumerate(row)]
             for ii,row in enumerate(M)]
        damp = [pos(-upper(M[k][k])) for k in range(6)]
        widths = [one,one,one,small,small,one] if i < n else [one]*6
        v = [upper(q+width) for q,width in zip(z,widths)]
        for k in range(3):
            w = [upper(a+dr*(dot(row,v)+t))
                 for a,row,t in zip(z,T,forcing)]
            if not k:
                assert all(a.hi < b.lo for a,b in zip(w,v)), (name,i)
            v = w
        # Discount only the old value. All forcing is integrated
        # without any damping. v bounds the entire cell.
        z = [upper(a/(1+dp*dr)+dr*(dot(row,v)+t))
             for a,row,t,dp in zip(z,T,forcing,damp)]
        excess = v[0]+v[1]+absup((b0[0]+b0[1])*h)*v[3]+dc
        if worst is None or excess.hi > worst.hi:
            worst = upper(excess)
        if r.lo >= R.hi:
            break
    assert r.lo >= R.hi and slope is not None
    return worst, slope, i+1, lower(r)

def verify(name):
    cuts = EXPOSURE if name == 'shared' else FIVE if name == 'mixture' else AGE
    results = []
    a = 1000
    for t, count, n, nt in cuts:
        bounds = [f(a*count+(t-a)*i,1000*count) for i in range(count+1)]
        block = []
        for lo,hi in zip(bounds,bounds[1:]):
            s = I(lo.lo,hi.hi)
            excess,slope,steps,r = radial_tube(name,s,n,nt)
            block.append((excess,slope))
            results.append([name,upper_text(lower(s)),upper_text(upper(s)),
                            n,nt,steps,upper_text(excess),upper_text(slope),
                            upper_text(r)])
            assert excess.hi < 0, (name,str(s),str(excess))
            assert slope.hi < 0, (name,str(s),str(slope))
        print(name, a, t, count, 'excess, slope',
              *(upper_text(I(max(q[k].hi for q in block))) for k in (0,1)),
              flush=True)
        a = t
    assert a == 1225
    return results

def main():
    rows = []
    for name in RULES:
        rows.extend(verify(name))
    DATA.mkdir(exist_ok=True)
    with (DATA/'tube_chains.tsv').open('w',encoding='ascii',newline='') as file:
        out = csv.writer(file, delimiter='\t', lineterminator='\n')
        out.writerow('network s_lo s_hi n_phase n_tail steps excess_hi slope_hi end_lo'.split())
        out.writerows(rows)

if __name__ == '__main__':
    main()
