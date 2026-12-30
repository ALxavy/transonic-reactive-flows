"""Validated angular response for the 88-step chain at pressure 2.331.

Run many_example.py first to certify the radius and phase boxes used here.
The functions below use only integer interval arithmetic and exact rational
comparisons. The proof of strict decrease with spectral parameter mu is
analytic and given in the article. Work in phase x=K*tau throughout.
"""
from csv import writer
from pathlib import Path
from boxmath import B, I, frac as f, inlet, R, A, b, H
from many_example import K, boxes, profiles

# Even indices in increasing phase X have positive radial pressure derivative.
# The interval endpoints in mu are integers. The corresponding cap spectral
# determinant is tested on the ENTIRE interval, not just its endpoints.
TESTS = {2: (3826, 3828), 4: (753, 754), 6: (297, 298),
         8: (98, 99), 10: (146, 147)}
ORDER = 100


def gap(lo, hi):
    """Sign and strict lower bound for abs(sum(q_j)), q_j=j*c_j/mu.

    c_0=1, c_j/c_{j-1}=[j(j-1)-mu]/(4*j*j) in z=2*(1-cos theta).
    At the wall z=1 the regular Neumann condition for mu>0 is sum(q_j)=0.
    Expand q_j in t=(2*mu-lo-hi)/(hi-lo). Coefficients are integers over
    the common denominator den. For j>=ORDER the l1 norm of the polynomial
    multiplier is at most 1/4, so the omitted tail is bounded by ||q_N||/3.
    """
    assert 0 < lo < hi <= ORDER*(ORDER+1)
    term = [-1]
    total = [-1]
    den = 4
    for j in range(1, ORDER):
        d = 2*j*(j+1)
        term = [(d-lo-hi)*a-(hi-lo)*c
                for a, c in zip(term+[0], [0]+term)]
        total = [4*d*a+c for a, c in zip(total+[0], term)]
        den *= 4*d
    margin = 3*(abs(total[0])-sum(map(abs, total[1:]))) - sum(map(abs, term))
    assert margin > 0, ('inconclusive spectral test', lo, hi)
    lower = f(margin, 3*den)
    assert lower.lo > 0
    return 1 if total[0] > 0 else -1, I(lower.lo)


def rhs(state, hs, mu, second=False):
    """Physical pressure response, x derivative and optional x acceleration."""
    r, j, c, e, m, v = state       # r, J, C, eta, M, v_1
    d = (j*j - 4*A*b*hs[0]).sqrt()
    u = 2*b*hs[0]/(j+d)
    w = j-u
    F = 2*w/r
    wj = 1 + u/d
    a = 2*b*u/(r*d)
    q = b*K*hs[1]/u
    Z = q/d - wj*F
    D = (wj-1)*w
    L = (F*w-q)/d
    p = wj*c + Z*e - D*m
    cp = a*c-F*e/r+L*m
    rx = u/K
    jx = rx*F
    cx = rx*cp
    ex = rx*(w*m-c)/d
    mx = mu*v/(r*K)
    vx = -rx*(v+p)/r
    nxt = (rx, jx, cx, ex, mx, vx)
    if not second:
        return 2*p/(R*R), nxt
    ux = (b*hs[1]-u*jx)/d
    dx = jx-2*A*ux
    wx = jx-ux
    Fx = (2*wx-F*rx)/r
    wjx = (ux-(wj-1)*dx)/d
    ax = (2*b*wjx-a*rx)/r
    qx = (2*b*K*hs[2]-q*ux)/u
    Zx = (qx-(q/d)*dx)/d - wjx*F-wj*Fx
    Dx = wjx*w+(wj-1)*wx
    Lx = (Fx*w+F*wx-qx-L*dx)/d
    px = wjx*c+wj*cx+Zx*e+Z*ex-Dx*m-D*mx
    cpx = ax*c+a*cx-(Fx*e+F*ex-F*e*rx/r)/r+Lx*m+L*mx
    rxx = ux/K
    jxx = rxx*F+rx*Fx
    cxx = rxx*cp+rx*cpx
    exx = (rxx*(w*m-c)+rx*(wx*m+w*mx-cx)-dx*ex)/d
    mxx = (mu*vx/K-rx*mx)/r
    vxx = -(rxx*(v+p)+rx*(vx+px)+rx*vx)/r
    return nxt, (rxx, jxx, cxx, exx, mxx, vxx)


def enclose(X, s, mu, N):
    """Contains the response at every (X,s) in the box with r(X)=R."""
    assert K == 3600 and 0 < X.lo <= X.hi <= 128*B and mu > 0
    up, j = inlet(s)
    d = (j*j-4*A*b*H).sqrt()
    u = 2*b*H/(j+d)
    state = (s, j, 2*(j-up)/s, f(1), f(0), (up-u)/s)
    bounds = (f('.0003'), f('.001'), f('.01'), f('.003'), f(mu, 3000), f('.003'))
    for i in range(N):
        left = X.lo*i//N
        right = I(X.lo*(i+1)//N) if i+1 < N else X
        h = right-I(left)
        assert h.lo > 0
        # Strict first-exit inclusion for a whole phase step. The last step
        # ends at an interval of phases, all earlier step lengths are exact.
        tube = tuple(y.widen((c*h).hi+1) for y, c in zip(state, bounds))
        speed, acceleration = rhs(tube, profiles(I(left,right.hi),2), mu, True)
        assert all(max(abs(a.lo),abs(a.hi)) < z.lo
                   for a,z in zip(speed,bounds)), ('Picard', mu, i, list(map(str,speed)))
        start = rhs(state, profiles(I(left),1), mu)[1]
        state = tuple(y+h*(v+h*a/2)
                      for y,v,a in zip(state,start,acceleration))
    assert state[0].lo <= R.lo <= R.hi <= state[0].hi
    # The intended pair (X,s) solves r(X;s)=R, so use the exact exit radius.
    return rhs((R,)+state[1:], profiles(X,1), mu)[0]


def run():
    rows = []
    for i, X, s in boxes():
        if i not in TESTS:
            continue
        lo, hi = TESTS[i]
        sg, low = gap(lo, hi)
        steps = max(24, (4*X.hi+B-1)//B)
        y0, y1 = (enclose(X, s, m, steps) for m in (lo,hi))
        print(i, X, s, (lo,hi), y0, y1, 'Neumann sign',sg,'margin',low,'steps',steps)
        assert y0.lo > 0 and y1.hi < 0, (i,str(y0),str(y1))
        rows.append((i, X, s, lo, hi, y0, y1, sg, low.lo, steps))
    assert [row[0] for row in rows] == sorted(TESTS)
    target = Path(__file__).resolve().parent/'data'/'many_angular.tsv'
    target.parent.mkdir(exist_ok=True)
    with target.open('w',encoding='utf-8',newline='') as file:
        out = writer(file,delimiter='\t',lineterminator='\n')
        out.writerow(('index_X','X','s','mu_lo','mu_hi','physical_response_lo',
                      'physical_response_hi','wall_sign','abs_wall_lower_1e-20','steps'))
        out.writerows(rows)
    print('All five positive-slope branches are nonresonant.')


if __name__ == '__main__':
    run()
