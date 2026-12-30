"""按精修稿所列公式检查标量界和数据舍入。只用标准库。
程序读取随包的区间结果，不能代替生成这些结果的区间积分或解析证明。
在“复算”文件夹运行 python verify_bounds.py。
"""
import csv
import math
import sys
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise SystemExit("Please run without -O so that numerical assertions are checked.")
root = Path(__file__).resolve().parent
data = root / "单步及相图" / "data"

def rows(name):
    with (data / name).open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))

def enclosure(x, digits=30):
    scale = 10**digits
    z = math.isqrt(x.numerator * scale**2 // x.denominator)
    assert z*z <= x*scale**2 < (z+1)**2
    return F(z, scale), F(z+1, scale)

def exp_minus_lower(x):
    # Taylor's theorem: the remainder after the odd term has positive sign.
    assert x >= 0
    return sum((-x)**i / math.factorial(i) for i in range(8))

m, A, b, R, qmax = 2, F(6,7), F(2,7), F(5,4), F(2,5)
dmin, wmin, umax = map(F, ("0.869", "1.489", "0.87"))
beta0, beta1 = F(5,7), F("1.8")
assert R**2 / m == F(25,32) and F(25,32) * umax**2 < F(".592")
assert 2*F(33,14)-3*umax-beta1+(2*F(".408")-beta1)*(R-1)>0
assert 2*(F(33,14)-F(".41")/R**2) < F("4.2")
assert F(".573")*beta1-2*wmin/R**2+beta1**2/dmin < F("4.2")
assert beta0 + F("4.2")*(R-1) < beta1
for beta, factor, bound in [(beta0,1,F("1.35")),(beta1,2,F(".20"))]:
    assert exp_minus_lower(factor*beta*(R-1)/dmin) * (2*wmin/R-beta) > bound
print("PASS inverse estimates: 1.35, 0.20, 25/32, 0.592")

df2 = F(39,35)**2 * 5 - 4*A*b*F(9,2)
assert df2 == F(9,5)
a0,a1 = enclosure(df2)
b0,b1 = enclosure(df2-4*A*b*qmax)
C_lo, C_hi = (m/(2*A*R**2)*z for z in (a0-b1, a1-b0))
assert F(".11571857520864") < C_lo <= C_hi < F(".11571857520865")
assert C_hi / 5 < F(".02315")
print("PASS 0.11571857520864 < C* < 0.11571857520865; C*/5 < 0.02315")

t1 = qmax/((80+F(1,50))*sum(500**i for i in range(5)))
assert t1 == F(20,250563627254501)
assert F("3.99095e-15") < t1/20 < F("3.99105e-15")
assert t1/20 < F(".06")*t1 < F("1.46")*t1 < F("1.17e-13")
levels = {r["threshold"]: r for r in rows("phase_index.tsv")}
lo, hi = levels["oxygen_m1"], levels["oxygen_M1"]
points = [F(levels["Pf"]["hi"]), F(lo["lo"]), F(lo["hi"]), F("2.330883989"),
          F("2.331"), F("2.331119688"), F(hi["lo"]), F(hi["hi"]), F(levels["age_M1"]["lo"])]
assert all(a<b for a,b in zip(points,points[1:]))
assert lo["age_above_total"] == lo["oxygen_above_total"] == "11"
assert points[5]-points[3] > F("2.3569e-4") > 2_000_000_000*F("1.17e-13")
print("PASS width ratio > 2,000,000,000 (using enclosed critical pressures)")

with (root/"五条两步链"/"certified.csv").open(encoding="utf-8-sig",newline="") as inp:
    cert = list(csv.DictReader(inp))
table = [
 ("1.3218e-15","8.8667e-16"),("2.8142e-14","1.8878e-14"),("5.6847e-13","3.8134e-13"),
 ("1.4218e-11","9.5375e-12"),("2.8359e-10","1.9024e-10"),("7.1262e-9","4.7804e-9"),
 ("1.4151e-7","9.4931e-8"),("3.5718e-6","2.3960e-6"),("7.0600e-5","4.7367e-5"),
 ("1.8024e-3","1.2110e-3"),("3.1290e-2","2.2476e-2")]
assert len(cert) == len(table) == 11
for i,(r,pair) in enumerate(zip(cert,table),start=1):
    assert int(r["i"]) == i
    for col,display in zip(("t","distance"),pair):
        halfunit = F(10)**(int(display.split("e")[1])-4)/2
        assert F(display)-halfunit < F(r[col+"_lo"]) <= F(r[col+"_hi"]) < F(display)+halfunit
assert F(cert[-1]["distance_lo"])/F(cert[0]["distance_hi"]) > F("2.525e13")
assert F(cert[-1]["distance_hi"])/F(cert[0]["distance_lo"]) < F("2.535e13")
print("PASS Table 3.2: 22 entries and distance ratio")

def heat_percent(x, weights):
    # S_88(x) is obtained from the finite Poisson sum. Enclose exp(-x)
    # by applying the alternating series at x/256 and repeated squaring.
    z = x/256
    assert 0 < z < 1
    s = sum((-z)**i/math.factorial(i) for i in range(22))
    e0,e1 = s**256,(s+z**22/math.factorial(22))**256
    v,total,weighted = F(1), F(0), F(0)
    for i in range(1,89):
        total += v
        weighted += weights[i]*total
        v *= x/i
    return (100*(1-e1*weighted/qmax),100*(1-e0*weighted/qmax))

for file,extra,reported in [
    ("many_roots.tsv",[".018",".043",".073",".096",".16912"],[".0675","99.8682"]),
    ("oxi_roots.tsv",[".01320",".04050",".07300",".11100",".16142"],[".0749","96.5597"])]:
    weights = {i:F("1e-5") for i in range(1,89)}
    for i,q in zip((3,12,30,56,88),extra):
        weights[i] += F(q)
    assert sum(weights.values()) == qmax
    rlist = rows(file)
    assert len(rlist) == 11
    for r,p in zip((rlist[0],rlist[-1]),reported):
        low = heat_percent(F(r["X_lo"]),weights)[0]
        high = heat_percent(F(r["X_hi"]),weights)[1]
        assert F(p)-F(".00005") < low <= high < F(p)+F(".00005")
print("PASS endpoint heat fractions in percent: 0.0675, 99.8682, 0.0749, 96.5597")

checks = {r["quantity"]:(F(r["lower"]),F(r["upper"])) for r in rows("primitive_check.tsv")}
for key,lower,upper in (("s_derivative","-4.681","-4.680"),("k_derivative","-0.01292","-0.01286")):
    assert F(lower) < checks[key][0] <= checks[key][1] < F(upper)
assert checks["corner_0"][0] > F("1.22e-7") and checks["corner_1"][1] < -F("1.09e-7")
P, eps, ell = F("2.50645226"), F(".00006"), 6
width = F(".002")*2*eps/ell
assert (P-width,P+width)==(F("2.50645222"),F("2.50645230"))
assert F(".01286")*F(".2") > F(".0024")
assert F(".01286")*19*F("4.5")/F(".014") > F("4.681")
print("PASS derivative bounds, corners and pressure band for ell = 6")
