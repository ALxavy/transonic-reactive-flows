"""Certified parity coefficients for the one-step age law at Tm/T=3/2.

Run critical_bound.py first. Its monotonicity and endpoint tests imply
the two input intervals S and MSTAR below. No floating point is used.
Arithmetic, the interval square root and incident root use boxmath.py.
"""
import csv
from pathlib import Path

from boxmath import B, I, R, A, b, frac as f, box, inlet, ceildiv

S = box("1.2112648106", "1.2112648108")
MSTAR = box("371.67500", "371.67502")
ZERO, ONE = f(0), f(1)
G, GAMMA, RATE = f(2, 5), f(7, 5), f(5, 2)
SCALE = 1024


def mag(x):
    return max(-x.lo, x.hi)


def hull(x, y):
    return I(min(x.lo, y.lo), max(x.hi, y.hi))


def divide(x, y):
    if type(y) is I and y.hi < 0:
        return (-x) / (-y)
    return x / y


class Jet:
    """Taylor coefficients in physical radius, including the constant term."""
    __slots__ = ("a",)

    def __init__(self, coefficients):
        self.a = list(coefficients)

    def const(self, value):
        return Jet([value if type(value) is I else f(value)] + [ZERO]*(len(self.a)-1))

    def __neg__(self):
        return Jet(-x for x in self.a)

    def __add__(self, other):
        if type(other) is not Jet:
            return Jet([self.a[0] + other] + self.a[1:])
        return Jet(x+y for x, y in zip(self.a, other.a))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if type(other) is not Jet:
            return Jet(x*other for x in self.a)
        a, c = self.a, other.a
        return Jet(sum(a[i]*c[k-i] for i in range(k+1))
                   for k in range(min(len(a), len(c))))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if type(other) is not Jet:
            return Jet(divide(x, other) for x in self.a)
        a, c, out = self.a, other.a, []
        for k in range(min(len(a), len(c))):
            out.append(divide(a[k]-sum(c[i]*out[k-i] for i in range(1, k+1)), c[0]))
        return Jet(out)

    def __rtruediv__(self, other):
        return self.const(other) / self

    def sqrt(self):
        out = [self.a[0].sqrt()]
        for k in range(1, len(self.a)):
            out.append((self.a[k]-sum(out[i]*out[k-i] for i in range(1, k)))/(2*out[0]))
        return Jet(out)

    def derivative(self):
        return Jet(i*self.a[i] for i in range(1, len(self.a)))


def mat(n, rule):
    return [[rule(i, j) for j in range(n)] for i in range(n)]


def mul(a, c):
    columns = list(zip(*c))
    return [[sum(x*y for x, y in zip(line, col)) for col in columns] for line in a]


def apply(a, x):
    return [sum(v*w for v, w in zip(row, x)) for row in a]


def at(a, k=0):
    return [[x.a[k] for x in row] for row in a]


def background(r, state):
    J, h, beta = state
    H = -h*G + f("4.9")
    delta = (J*J-H*(4*A*b)).sqrt()
    u = H*(2*b)/(J+delta)
    W = J-u
    C = (H-u*u/2)*G
    return u, W, C, delta


def rhs(r, state):
    J, h, beta = state
    u, W, C, delta = background(r, state)
    F = 2*W/r
    return F, -h*RATE/u, beta*beta/delta+beta*(2*b)*u/(r*delta)-F/r


def gas_jets(r, state, degree):
    x = Jet([r])
    U = [Jet([v]) for v in state]
    for k in range(1, degree+1):
        F = rhs(x, U)
        for w, v in zip(U, F):
            w.a.append(v.a[k-1]/k)
        x.a.append(ONE if k == 1 else ZERO)
    return x, U


def initial(s):
    U, J = inlet(s)
    state = [J, ONE, 2*(J-U)/s]
    u, W, C, delta = background(s, state)
    c = C.sqrt()
    rho = 2/(s*s*u)
    a_minus = (9/(U*U)-1)/5
    pV = -4*rho*u/(GAMMA+1)
    uV = 2*(1+a_minus)/(GAMMA+1)
    rV = -4*rho*a_minus/((G+2*a_minus)*U)
    speed = [pV-rho*c*uV, pV+rho*c*uV, rV-pV/C, ZERO]
    # Shift the stationary jump back to fixed physical radius.
    Ulog = 2*a_minus/(s*(1-a_minus))
    ur = (G-2*u*C/s)/(C-u*u)
    du = -u*Ulog-ur
    drho = rho*(Ulog+ur/u)
    dp = rho*u*(state[2]+u*Ulog-2*W/s+ur)
    position = [dp-rho*c*du, dp+rho*c*du, drho-dp/C, -1/u]
    return state, speed, position


def matrices(r, state, psi):
    """Return S1, S2, (B1_ii,B2_ii), normalized material matrix, transform."""
    J, h, beta = state
    u, W, C, delta = background(r, state)
    c = C.sqrt()
    rho = 2/(r*r*u)
    ur = (h*G-2*u*C/r)/(C-u*u)
    pr = -rho*u*ur
    div = ur+2*u/r
    rhor = -rho*div/u
    Cr = (h/u-u*ur)*G
    Zr = rhor*c+rho*Cr/(2*c)
    Gp = (2-r*beta/delta)/(u*(2*W-(1+u/delta)*r*beta))
    Ga = u*(rhor-Gp*pr)
    mass = rho*h*G
    bh = mass/C
    one, zero = h.const(ONE), h.const(ZERO)
    v = [u-c, u+c]
    L = [zero, 1/v[0]-1/v[1], 1/v[0]-1/u, 1/v[0]-1/u]
    D = mat(4, lambda i, j: zero)
    for j in range(4):
        p = one/2 if j < 2 else zero
        vel = (2*j-1)*p/(rho*c) if j < 2 else zero
        q = p/C+(one if j == 2 else zero)
        nu = one if j == 3 else zero
        om = (q-Gp*p-Ga*nu)*psi
        heat = h*G*q+mass*(om-nu*RATE)
        psource = -pr*vel-div*GAMMA*p-2*rho*C*vel/r+heat
        usource = -ur*vel+pr*q/(rho*rho)
        for i in (0, 1):
            D[i][j] = (psource+(2*i-1)*rho*c*usource)/v[i]+(2*i-1)*Zr*vel
        D[2][j] = (-rhor*vel-div*q+(pr*vel+div*GAMMA*p-heat)/C)/u+Cr*p/(C*C)
        D[3][j] = (om-vel/u)/u
    same = lambda i, j: i == j or (i >= 2 and j >= 2)
    B0 = mat(4, lambda i, j: D[i][j] if same(i, j) else zero)
    S1 = mat(4, lambda i, j: zero if same(i, j) else D[i][j]/(L[j]-L[i]))
    DS, SB = mul(D, S1), mul(S1, B0)
    S2 = mat(4, lambda i, j: zero if same(i, j) else
             (DS[i][j]-S1[i][j].derivative()-SB[i][j])/(L[j]-L[i]))
    # The diagonal blocks of S_i' and S_i B_k vanish for i>0.
    DS2 = mul(D, S2)
    scalars = [DS[0][0], DS[1][1], DS2[0][0], DS2[1][1]]
    # P maps (Ze,nu) to (Ze+bh*nu,-nu), and P^2=I.
    P = [[one, bh], [zero, -one]]
    M = [[-div/u-h*G/(u*C)-D[0][0], -bh*G*u*ur/C],
         [-one*psi/u, -(bh+Ga)*psi/u-D[0][0]]]
    first = mul(mul(P, [row[2:] for row in DS[2:]]), P)
    material = mat(4, lambda i, j: M[i % 2][j % 2] if i//2 == j//2
                   else first[i-2][j]/SCALE if i >= 2 else zero)
    return S1, S2, scalars, material, P


def endpoint(r, state, psi):
    S1, S2, _, _, P = matrices(*gas_jets(r, state, 1), psi)
    return at(S1), at(S2), at(P)


def propagate_jets(material, order):
    # G_k(r) X(r) is X^(k)(r)/k! whenever X'=material*X.
    F = [at(material, k) for k in range(order)]
    Gs = [mat(4, lambda i, j: ONE if i == j else ZERO)]
    for k in range(1, order+1):
        p = [mul(F[i], Gs[k-1-i]) for i in range(k)]
        Gs.append(mat(4, lambda i, j: sum(m[i][j] for m in p)/k))
    return F[0], Gs


def coefficients(r, state, psi, order):
    x, U = gas_jets(r, state, order)
    _, _, integrands, material, _ = matrices(x, U, psi)
    F, Hs = propagate_jets(material, order)
    terms = [[v.a[k] for v in U]+[v.a[k-1]/k for v in integrands]
             for k in range(1, order+1)]
    return terms, F, Hs


def advance(r, dr, Z, material, psi, order):
    # Uniform derivative bounds are proved afresh by strict box inclusion.
    ri = hull(r, r+dr)
    tube = [v.widen(6*dr.hi+1) for v in Z[:3]]
    assert all(mag(v) < 6*B for v in rhs(ri, tube))
    # Each smooth component at the unknown Taylor remainder point is
    # enclosed using the same differential recurrences on the whole tube.
    tail, M, Gm = coefficients(ri, tube, psi, order)
    terms, _, Gs = coefficients(r, Z[:3], psi, order-1)
    delta = tail[-1]
    for t in reversed(terms):
        delta = [x+dr*y for x, y in zip(t, delta)]
    Z = [x+dr*y for x, y in zip(Z, delta)]
    # ||Phi-I||_inf <= theta/(1-theta) for the local transition Phi.
    theta = ceildiv(dr.hi*max(sum(mag(x) for x in row) for row in M), B)
    assert theta < B//2
    tube_phi = mat(4, lambda i, j: ZERO if i < 2 <= j else
                   (ONE if i == j else ZERO).widen(2*theta))
    T = mul(Gm[-1], tube_phi)
    for t in reversed(Gs):
        T = mat(4, lambda i, j: t[i][j]+dr*T[i][j])
    return Z, apply(T, material)


def certify(n=128, order=6, s=S, psi=-MSTAR):
    assert n >= 1 and order >= 2
    Z, speed, position = initial(s)
    S1, S2, P = endpoint(s, Z, psi)
    u1 = [x-y for x, y in zip(position, apply(S1, speed))]
    u2 = [-x-y for x, y in zip(apply(S1, u1), apply(S2, speed))]
    # All coefficients are divided by A=d_- E_-. The unknown exponent
    # cancels using d_+ E_+ = -A at the critical trace.
    lead = [divide(v, speed[0]) for v in apply(P, speed[2:])]
    correction = [divide(v, speed[0])/SCALE for v in apply(P, u1[2:])]
    material = lead+correction
    Z += [ZERO]*4
    dr = (R-s)/n
    for k in range(n):
        Z, material = advance(s+dr*k, dr, Z, material, psi, order)
    S1, S2, P = endpoint(R, Z[:3], psi)
    c, q = [], []
    for i in range(2):
        e = divide(ONE if i == 0 else -ONE, speed[i])
        first, second = Z[3+i], Z[5+i]
        E1 = S1[0][i]+S1[1][i]
        E2 = S2[0][i]+S2[1][i]
        c.append(e*(u1[i]+(first+E1)*speed[i]))
        q.append(e*(u2[i]+(first+E1)*u1[i]+
                    (second+first*first/2+E1*first+E2)*speed[i]))
    m0 = apply(P, material[:2])
    m1 = apply(P, [x*SCALE for x in material[2:]])
    def row(T, x):
        return sum((T[0][i+2]+T[1][i+2])*x[i] for i in range(2))
    c.append(row(S1, m0))
    q.append(row(S1, m1)+row(S2, m0))
    def parity(sign):
        return (q[0]+q[1]+sign*q[2]+
                (c[1]*c[1]-c[0]*c[0]+2*c[2]*c[2]+
                 sign*c[2]*(c[0]+3*c[1]))/2)
    return c, q, parity(1), parity(-1)


def decimal(n):
    """Exact decimal representation of an endpoint n/B."""
    whole, tail = divmod(abs(n), B)
    return ("-" if n < 0 else "") + str(whole) + "." + str(tail).zfill(len(str(B))-1)


if __name__ == "__main__":
    c, q, even, odd = certify()
    def inside(x, lower, upper):
        assert f(lower).hi < x.lo <= x.hi < f(upper).lo
    inside(c[0], "75.7145", "75.7147")
    inside(c[1], "176.5349", "176.5351")
    inside(c[2], "2.1254", "2.1255")
    inside(q[0], "570.34", "570.37")
    inside(q[1], "-46273.54", "-46273.44")
    inside(q[2], "40.25", "40.34")
    inside(even, "-32299.20", "-32298.95")
    inside(odd, "-33666.38", "-33666.13")
    print("C_i / A", *c)
    print("Q_i / A", *q)
    print("B(+1)", even)
    print("B(-1)", odd)
    out = Path(__file__).resolve().parent / "data"
    out.mkdir(exist_ok=True)
    with (out/"critical_parity.tsv").open("w", encoding="ascii", newline="") as file:
        writer = csv.writer(file, delimiter="\t", lineterminator="\n")
        writer.writerow(["quantity", "lo", "hi"])
        names = ("C_minus_over_A", "C_plus_over_A", "C_m_over_A",
                 "Q_minus_over_A", "Q_plus_over_A", "Q_m_over_A",
                 "B_even", "B_odd")
        for name, value in zip(names, [*c, *q, even, odd]):
            writer.writerow([name, decimal(value.lo), decimal(value.hi)])
