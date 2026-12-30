"""Find eleven candidate roots by backward integration, with a mesh check.

Run with Python 3.10+ (standard library only).  This is a numerical locator,
not an interval proof.  Both meshes integrate the downstream equations independently.
"""
import csv
from bisect import bisect_left
from decimal import Decimal as D, getcontext
from functools import lru_cache
from pathlib import Path


getcontext().prec = 44
N, L = 5, 500
Q, delta = D(2) / 5, D(1) / (10 * N)
t1 = Q / ((80 + delta) * sum(L**j for j in range(N)))
times = tuple(t1 * L**j for j in range(N))
R, A, b, H0 = D(5) / 4, D(6) / 7, D(2) / 7, D(9) / 2
Wexit = 57 * D(5).sqrt() / 70 + D(25) / 32 * (t1 / 20)


@lru_cache(maxsize=50000)
def enthalpy(t):
    # Integral of each rate from zero to t, without quadrature.
    H = H0
    for tau in times:
        x = t / tau
        # The omitted total heat tail for x >= 150 is below 5e-63.
        e = (-x).exp() if x < 150 else D(0)
        H += tau * (80 + delta - (80 + delta + 80 * x) * e)
    return H


def upstream(s):
    U = D(5).sqrt()
    for _ in range(9):
        z = (9 - U * U) / 5
        f = z**5 * U**2 * s**4 - 4
        df = 2 * U * s**4 * z**4 * (z - U * U)
        U -= f / df
    if not (2 <= U < 3 and abs(((9 - U**2) / 5)**5 * U**2 * s**4 - 4) < D('1e-38')):
        raise ArithmeticError("upstream inversion failed")
    return A * U + b * H0 / U


def rhs(t, r, J):
    H = enthalpy(t)
    u = 2 * b * H / (J + (J * J - 4 * A * b * H).sqrt())
    return u, 2 * u * (J - u) / r


def step(t, end, r, J):
    # Modified midpoint with endpoint smoothing.  Extrapolate in 1/m^2.
    old = []
    f, g = rhs(t, r, J)
    for m in range(2, 17, 2):
        h = (end - t) / m
        a, c, v, w = r, J, r + h * f, J + h * g
        for j in range(1, m):
            p, q = rhs(t + j * h, v, w)
            a, c, v, w = v, w, a + 2 * h * p, c + 2 * h * q
        p, q = rhs(end, v, w)
        x, y = (a + v + h * p) / 2, (c + w + h * q) / 2
        row = [(x, y)]
        for j, (x0, y0) in enumerate(old, 1):
            k = m - 2 * j
            x += (x - x0) * k**2 / (m**2 - k**2)
            y += (y - y0) * k**2 / (m**2 - k**2)
            row.append((x, y))
        old = row
    return old[-1]


def shoot(t, grid):
    H = enthalpy(t)
    u = 2 * b * H / (Wexit + (Wexit**2 + 2 * b**2 * H).sqrt())
    r, J = R, Wexit + u
    for j in range(bisect_left(grid, t) - 1, -1, -1):
        r, J = step(t, grid[j], r, J)
        t = grid[j]
    return J - upstream(r), R - r


def locate(lo, hi, grid):
    # Safeguarded secant; intervals select the rising or falling branch.
    x, y = lo, hi
    f, _ = shoot(x, grid)
    g, length = shoot(y, grid)
    if f * g >= 0:
        raise ArithmeticError(("bracket fails", lo, hi, f, g))
    left = f
    for _ in range(65):
        if abs(g) < D("1e-20") * y:
            return y, length
        z = y - g * (y - x) / (g - f) if g != f else lo
        if not lo < z < hi:
            z = (lo + hi) / 2
        x, f, y = y, g, z
        g, length = shoot(y, grid)
        if g * left > 0:
            lo = y
        else:
            hi = y
    raise ArithmeticError("root iteration did not converge")


def roots(subdivisions):
    # Uniform cells in log_2(1+64*t/t1); halve that spacing on the fine grid.
    # Even the smallest positive root spans at least two coarse cells.
    grid = [D(0)]
    offset = t1 / 64
    ratio = D(2) ** (D(1) / subdivisions)
    while grid[-1] < 12 * times[-1]:
        grid.append((offset + grid[-1]) * ratio - offset)
    yield locate(D(0), t1 / 10, grid)
    for tau in times:
        yield locate(tau / 10, 2 * tau, grid)
        yield locate(2 * tau, 12 * tau, grid)


def main():
    print("t1 =", t1, "p - Pf =", t1 / 20, flush=True)
    rows = []
    for i, ((tc, lc), (t, length)) in enumerate(zip(roots(2), roots(4)), 1):
        dt, dl = abs(tc / t - 1), abs(lc / length - 1)
        print(i, f"{t:.13E}", f"{length:.13E}", f"{dt:.3E}", f"{dl:.3E}", flush=True)
        if max(dt, dl) > D("2e-14"):
            raise ArithmeticError("coarse and fine grids disagree")
        rows.append((i, f"{t:.13E}", f"{length:.13E}", f"{dt:.5E}", f"{dl:.5E}"))
    if len(rows) != 11:
        raise ArithmeticError("wrong number of candidates")
    with Path(__file__).with_suffix(".csv").open("w", encoding="utf-8", newline="") as stream:
        out = csv.writer(stream)
        out.writerow(["i", "t", "ell", "rel_mesh_t", "rel_mesh_ell"])
        out.writerows(rows)


if __name__ == "__main__":
    main()
