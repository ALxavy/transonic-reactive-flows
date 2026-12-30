"""A state-dependent, one-step rate with eleven positions and six
three-dimensionally stable shocks.  Standard-library integer enclosures.
Run as a separate process, as in verify_all.py.  No input TSV is used.

The shot variable is x=1-kappa_*(s). On each plateau the network
reduces to first-order kinetics with heat rate kappa*exp(-2.5*kappa*t),
t the physical age. Slope estimates are with respect to the constant
multiplier and shock position separately.
"""
import csv
from pathlib import Path
from types import SimpleNamespace as NS
import angle_gain as g
import angle_tube as tube
import critical_parity as cp
from boxmath import I, B, A, b, R, inlet, frac as f, box
from angle_gain import one, zero, c4, Dual, absmax, grid
S = box('1.21126462','1.21126500')
K = box('0.99994','1.00006')
PT = f('2.50645226')
YRAD = (1211264673686789,1211264701226699,1211264728766619,
        1211264756306549,1211264783846490,1211264811386441,1211264838926402,
        1211264866466374,1211264894006356,1211264921546349,1211264949086352)
DIR=Path(__file__).resolve().parent/'data'
def dec(z):
    n=abs(z)
    return ('-' if z<0 else '')+str(n//B)+'.'+str(n%B).zfill(20)
def dump(name,header,rows):
    DIR.mkdir(exist_ok=True)
    with (DIR/(name+'.tsv')).open('w',encoding='utf-8',newline='') as fp:
        w=csv.writer(fp,delimiter='\t',lineterminator='\n')
        w.writerow(header.split());w.writerows(rows)
def pressure(s,kappa,n=8,d=11):
    # cp uses the actual remaining fraction as its second unknown.
    cp.RATE=f('2.5')*kappa
    U,j=inlet(s)
    state=[j,one,2*(j-U)/s]
    step=(R-s)/n
    for i in range(n):
        x=s+step*i
        ri=I(x.lo,(x+step).hi)
        ys=[y.widen(8*step.hi) for y in state]
        assert all(absmax(w)<8*B for w in cp.rhs(ri,ys))
        left=cp.gas_jets(x,state,d-1)[1]
        tubejet=cp.gas_jets(ri,ys,d)[1]
        state=[]
        for l,t in zip(left,tubejet):
            y=t.a[d]
            for h in reversed(l.a): y=h+step*y
            state.append(y)
    u,W,C,delta=cp.background(R,state)
    return W*2/(R*R)
def crossing():
    rows=[]
    for i,z in enumerate(YRAD):
        k=one-f(i-5,100000)
        l=f(z-20,10**15);h=f(z+20,10**15)
        assert S.lo<l.lo<h.hi<S.hi
        pl=pressure(l,k)-PT;pr=pressure(h,k)-PT
        assert pl.lo>88*(B//10**15) and pr.hi<-88*(B//10**15),(i,pl.lo,pr.hi)
        rows.append([i+1,dec(k.lo),dec(l.lo),dec(h.hi),dec(pl.lo),dec(pr.hi),
                     'exp_stable_3d' if i%2==0 else 'nonlinear_unstable'])
        print(i+1,dec(pl.lo),dec(pr.hi),flush=True)
    # The full x chart for [-6e-5,6e-5].
    assert (pressure(I(S.lo),I(K.hi))-PT).lo>0
    assert (pressure(I(S.hi),I(K.lo))-PT).hi<0
    dump('coexist_roots','order kappa s_lo s_hi Pleft_minus_target_lo Pright_minus_target_hi class',rows)
    return rows

fraction_profile=g.profile
original_coeff=g.coeff
def profile(r,J,G,beta):
    # G is the fraction Y, kappa*G the heat rate.
    z=fraction_profile(r,J,G,beta)
    z.du=(G*K*c4-2*z.u*z.C/r)/z.D
    z.A0=z.du+2*z.u/r
    z.dC=(G*K/z.u-z.u*z.du)*c4
    z.dD=z.dC-2*z.u*z.du
    z.dV=((z.C/z.u-z.u*f('3.4'))*z.du+2*z.u*z.u/r)/(r*r)
    z.Ga=z.rho*(-z.A0+z.Gp*z.u*z.u*z.du)
    z.g1=-G*f('2.5')*K/z.u
    return z
def coeff(z,x,y,M,dual=False):
    # With zero feedback the last column has -0.4*g_t = kappa*g
    # in rows 0,1,3. The material age itself has source 1.
    assert M.lo==M.hi==0
    zz=NS(**vars(z));zz.G=z.G*K
    Q,al,T=original_coeff(zz,x,y,M,dual)
    W=[list(row) for row in T]
    for i in (0,1,3):W[i][4]=W[i][4]*K
    return Q,al,W
def prepare():
    g.profile=profile
    g.coeff=coeff
    tube.reset(S)
    g.w0=-g.us*(g.Jp-2*(g.j-g.us)/S)/g.ds-b*K/(g.us*g.ds)
    g.P0=(2/(S*S))*(g.Jp-2*(g.j-g.us)/S-g.w0)
    g.q0=-g.rs*g.w0/g.us
    g.Hi=g.rs*g.Cs*g.w0/g.Ds
    g.J0=g.P0+g.rs*g.us*g.w0
    g.e0=g.q0-g.P0/g.Cs
    g.prepare()
    assert g.Vs.lo>f('.84').hi
    assert min(z.dV.v.lo for z in g.nodes)>0

def slopes():
    # J_kappa, a_kappa at fixed physical r, and eta at fixed age.
    step=g.L/(1<<g.DEPTH)
    def rhs(z,d1,d2,eta):
        u,d,r,h,beta=[getattr(z,k).v for k in ('u','d','r','G','beta')]
        return (2*(1+u/d)*d1/r-2*b*h*d2/(r*d),
                1/u+K*d1/(u*d)-K*b*h*d2/(u*u*d),
                -beta*eta/d)
    X=[zero,zero,one]
    for z in g.nodes[:-1]:
        W=[v.widen(5*step.hi) for v in X]
        u=rhs(z,*W)
        assert all(absmax(w)<5*B for w in u)
        X=[v+step*w for v,w in zip(X,u)]
    d1,d2,eta=X
    z=g.nodes[-1]
    J,u,d,h,beta,F=[getattr(z,k).v for k in ('J','u','d','G','beta','j1')]
    E=f('4.9')-h*c4
    ks=2*((1+u/d)*d1-b*h*d2/d)/(R*R)
    ss=2*b*eta*(K*h-(E+u*u/2)*(F-beta))/(R*R*d*u)
    print('derivatives',ks,ss,dec(min(t.dV.v.lo for t in g.nodes)),flush=True)
    assert f('-.01292').hi<ks.lo<=ks.hi<f('-.01286').lo
    assert f('-4.681').hi<ss.lo<=ss.hi<f('-4.680').lo
    assert min(z.dV.v.lo for z in g.nodes)>f('.016').hi
    assert max(z.dV.v.hi for z in g.nodes)<f('.350').lo
    dump('coexist_bounds','item lower upper',[
          ('partial_kappa_P',dec(ks.lo),dec(ks.hi)),('partial_s_P',dec(ss.lo),dec(ss.hi)),
          ('Vprime',dec(min(z.dV.v.lo for z in g.nodes)),dec(max(z.dV.v.hi for z in g.nodes)))])
def modes():
    rows=[]
    def cert(a,b,n,gain):
        g.hits=0
        for t in grid(a,b,n):
            x,y=(t,one) if gain[1]=='X' else (one,t)
            assert g.energy(x,y,zero,gain),(a,b,str(t),gain,g.hits)
        rows.append([gain[1],a,b,gain[0],'inf',n,g.hits])
    for ev,end,sub,n0,n1 in [(True,'.88',8,0,16)]+[(False,'1.30',13,a,b) for a,b in [(0,20),(20,30),(30,35),(35,40)]]:
        for t in grid(0,end,sub):
            x,y=(t,one) if ev else (one,t)
            assert g.low(x,y,zero,box(n0,n1),not ev,2),(x,y,n0,n1)
        rows.append(['power_X' if ev else 'power_y',0,end,n0,n1,sub,2*sub])
    for a,b,c,n0,n1,j in [('1.15','1.30',2,40,90,8),
                           ('1.15','1.2',3,90,200,16),
                           ('1.15','1.177',3,200,320,16)]:
        nt=(n1-n0)//10
        for y in grid(a,b,c):
            for n in grid(n0,n1,nt):assert g.moderate(y,zero,n,j),(str(y),str(n))
        rows.append(['disc',a,b,n0,n1,c*nt,c*nt*j])
    cert(0,'.79',4,g.ev0)
    cert('.79','.88',4,g.ev1)
    cert(0,'1.1',32,g.propagating)
    cert('1.1','1.15',8,g.propagating)
    cert('1.177','1.20',16,g.glance0)
    cert('1.20','1.30',4,[90,'C','1.5','-.5','1.5','.03','.4','.8','.75'])
    cert('1.15','1.1655',16,[200,'C','2.35','.7','-.37','.012','.22','.5','.8'])
    cert('1.1655','1.167',15,[320,'C','3.4','.85','-.77','.012','.22','.5','.8'])
    cert('1.167','1.1684',28,[320,'Z','3.45','-.6','.56','.012','.22','.5','.8',0,0,'-.32','-.99'])
    cert('1.1684','1.177',18,[200,'C','3.5','-.65','.62','.012','.22','.5','.8'])
    dump('coexist_cover','test left right nlo nhi boxes cells',rows)
    print('uniform plateau test passed',len(rows),sum(z[-2] for z in rows),sum(z[-1] for z in rows))
if __name__=='__main__':
    prepare()
    slopes()
    modes()
    crossing()
