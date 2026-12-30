"""Certify the number of positive real radial growth rates for age laws.

Uses only agefull.py, enclose.py, boxmath.py and the standard library.
No tabulated enclosures are read. Run with assertions enabled.
"""
import csv
from agefull import (BLOCKS, DATA, B, I, f, box, lo, hi, hull, display,
                     R, one, env, geometry, gas)
from enclose import expneg


def imax(*values):
    return I(max(v.hi for v in values))


def imin(*values):
    return I(min(v.lo for v in values))


z0 = f(3, 4)
q0 = f(17)
einv = expneg(one)


def check(s,n,ne,nh):
    initial,path,resid,geo,ex = env(s,n,ne,nh)
    D,w2,w3,Ui = initial
    z1,z2 = path[-1][:2]
    r2,r3 = resid
    bm,bp,k = ex[5:8]
    ell = R-s
    j,eta,beta = geometry(s,n)[3]
    d,u = gas(j,box('4.5','4.9'))[:2]
    C = hi(4*ell*eta*(1+u/d)*(2*(j-u)/R-beta)/(R*R))
    M,P,K = hi(bm),hi(bp),hi(k)
    m,p,h = lo(bm),lo(bp),lo(k)
    def rg(i):
        return I(min(g[i].lo for g in geo),max(g[i].hi for g in geo))
    s2,s3,a3,a2 = map(rg,(0,1,3,4))
    assert min(s2.lo,s3.lo)>0 and (z0*lo(a2)).lo>B
    assert (z0*lo(a3)).lo>B and a3.hi >= a2.hi
    # (delay range, lower initial mass, lower distributed density)
    waves = ((a2,f('.98')*lo(w2),f('.98')*lo(ell)*lo(s2)),
             (a3,f('.9')*lo(w3)+lo(Ui),f('.9')*lo(ell)*lo(s3)))
    bare = m*lo(D)-M*z1-P*z2
    pos = h*(lo(D)-z1-r2)-r3
    assert (lo(D)-z1-r2).lo > 0 and pos.lo>0 and bare.lo>0

    # Real z from 0 to 3/4. The negative of the derivative of G
    # has these explicit lower bounds on each closed 1/100 bin.
    rem = K*(z1+r2)+r3
    A = hi(a3)
    def low(i):
        left,right = f(i,100),f(i+1,100)
        if (left*A).hi <= B:
            peak = A*expneg(left*A)
        else:
            peak = einv/left
        out = -rem*peak
        for scale,(a,initial,density) in zip((h,one),waves):
            x = right*hi(a)
            out += scale*lo(a)*(initial*expneg(x)+density*expneg(2*x/3)/2)
        return out
    low_min = imin(*(low(i) for i in range(75)))

    # A root at z>=3/4 must have q=alpha/z<17.
    assert (q0*h-M).lo > 0
    delta = (q0*h-M)*(lo(D)-z1)-(q0*h+P)*r2-q0*r3
    edge = z0*delta-C
    tail = delta-C
    for scale,(a,initial,density) in zip((q0*h+p,q0),waves):
        x = hi(a)
        edge += scale*(initial*expneg(x)+density*(1-expneg(z0*x))/x)
        tail += scale*density*(1-expneg(x))/x

    # Bound -F' for every z>=3/4 in two q bands.
    def high(left,right):
        t1 = right*K-m
        h1 = M if t1.hi<=M.hi else t1*expneg(1-M/t1)
        t2 = P+right*K
        h2 = imax(P,t2*expneg(1+p/t2))
        cost = P*hi(ell)*hi(s2)/(2*z0*lo(a2)*(1+left*h/P))
        return m*lo(D)-h1*z1-h2*r2-right*r3*einv-cost

    return [lo(v) for v in (bare,pos,low_min,delta,edge,tail,
                            high(f(0),f(10)),high(f(10),q0))]


def main():
    rows = []
    for a,b,k,n,ne,nh in BLOCKS:
        ends = [f(a*k+i*(b-a),1000*k) for i in range(k+1)]
        for x,y in zip(ends,ends[1:]):
            s = hull(x,y)
            row = check(s,n,ne,nh)
            assert all(v.lo>0 for v in row), [display(v) for v in row]
            rows.append([lo(s),hi(s),*row])
    mins = [imin(*col) for col in list(zip(*rows))[2:]]
    print(len(rows),'shock boxes, lower bounds')
    print(' '.join(display(v) for v in mins))
    # Fixed lower bounds used by the text.
    bounds = ['.366','.19','.01','.85','.10','.10','.1','.1']
    assert all(v.lo>f(b).hi for v,b in zip(mins,bounds))
    DATA.mkdir(exist_ok=True)
    with (DATA/'agepositive.tsv').open('w',encoding='ascii',newline='') as out:
        tab = csv.writer(out,delimiter='\t',lineterminator='\n')
        tab.writerow(('s_lo s_hi bare_lo G_lo minus_Gprime_lo delta_lo '
                      'edge_lo tail_lo minus_Fprime_0_lo minus_Fprime_10_lo').split())
        tab.writerows([display(v) for v in row] for row in rows)


if __name__ == '__main__':
    main()
