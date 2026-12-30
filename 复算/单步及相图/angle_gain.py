"""Strict interval exclusion tests for the one-step angular problem.

The only gas data supplied externally are the radius bracket of the
half-integer profile.  All interval endpoints use the integer grid in
boxmath.py.  No binary floating point participates in a comparison.
"""
from boxmath import I,B,inlet,frac as f,box,A,b,R,ceildiv
from functools import lru_cache
from types import SimpleNamespace as NS
from pathlib import Path
from math import isqrt
import csv
zero,one,c4,ga=f(0),f(1),f('.4'),f('1.4')
s=box('1.2112648106','1.2112648108')
L=R-s
U,j=inlet(s)
Jp=2*(j-U)/s
Cminus=(9-U*U)/5
den=c4*U*U+2*Cminus
pV=-4*2/(f('2.4')*s*s)
uV=2*(1+Cminus/(U*U))/f('2.4')
rhoV=-4*f('2.4')*2*Cminus/(s*s*den*den)
def absmax(a):return max(-a.lo,a.hi)
def hi(a):return I(a.hi)
def mag(a):return I(absmax(a))
def hull(a,b):return I(min(a.lo,b.lo),max(a.hi,b.hi))
def sq(a):return I(0 if a.lo<=0<=a.hi else min(a.lo*a.lo,a.hi*a.hi)//B,ceildiv(absmax(a)**2,B))
def mid(a):return I((a.lo+a.hi)//2)
def cell(k,N):return I(k*B//N,ceildiv((k+1)*B,N))
def grid(first,last,N):
    a=first if type(first)==I else f(first)
    b=last if type(last)==I else f(last)
    for k0 in range(N):
        yield a+cell(k0,N)*(b-a)

class Dual:
    """Value and derivative with respect to the physical radius."""
    __slots__=('v','d')
    def __init__(self,v,d=zero):
        self.v=v if type(v)==I else I(v*B)
        self.d=d
    def __add__(a,b):
        if type(b)==Dual:return Dual(a.v+b.v,a.d+b.d)
        return Dual(a.v+b,a.d)
    __radd__=__add__
    def __neg__(a):return Dual(-a.v,-a.d)
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        if type(b)==Dual:return Dual(a.v*b.v,a.d*b.v+a.v*b.d)
        return Dual(a.v*b,a.d*b)
    __rmul__=__mul__
    def __truediv__(a,b):
        if type(b)==Dual:
            w=a.v/b.v
            return Dual(w,(a.d-w*b.d)/b.v)
        return Dual(a.v/b,a.d/b)
    def __rtruediv__(a,b):return Dual(b)/a
    def sqrt(a):
        t=a.v.sqrt()
        return Dual(t,a.d/(2*t))
    def __str__(a):return str(a.v)+' '+str(a.d)

def profile(r,J,G,beta):
    E=-G*c4+f('4.9')
    d=(J*J-E*(4*A*b)).sqrt()
    u=(E*(2*b))/(J+d)
    W=J-u
    C=(E-u*u/2)*c4
    D=C-u*u
    rho=2/(r*r*u)
    V=D/(r*r)
    du=(G*c4-2*u*C/r)/D
    A0=du+2*u/r
    dC=(G/u-u*du)*c4
    dD=dC-2*u*du
    dV=((C/u-u*f('3.4'))*du+2*u*u/r)/(r*r)
    Gp=(2-r*beta/d)/(u*(2*W-(1+u/d)*r*beta))
    Ga=rho*(-A0+Gp*u*u*du)
    j1=2*W/r
    g1=-G*f('2.5')/u
    z1=beta*beta/d+beta*u*(2*b)/(r*d)-j1/r
    return NS(**locals())

def dualprofile(r,Z):
    p=profile(r,*Z)
    q=profile(Dual(r,one),Dual(Z[0],p.j1),Dual(Z[1],p.g1),Dual(Z[2],p.z1))
    q.u.d=p.du;q.V.d=p.dV
    return q

z0=dualprofile(s,(j,one,Jp))
us,rs,Cs,Ds,Vs,ds=(getattr(z0,k).v for k in ('u','rho','C','D','V','d'))
w0=-us*(Jp-2*(j-us)/s)/ds-b/(us*ds)
P0=(2/(s*s))*(Jp-2*(j-us)/s-w0)
q0=-rs*w0/us
delta=U-us
Hi=rs*Cs*w0/Ds
J0=P0+rs*us*w0
J1=pV+rs*us*uV+rs*delta
e0=q0-P0/Cs
e1=rhoV-pV/Cs

DEPTH=11
def tubes():
    """Picard tubes, second-order Taylor values with integral remainder."""
    global central
    N=1<<DEPTH
    step=L/N
    Z=(j,one,Jp)
    for k0 in range(N):
        rl=s+step*k0
        if 2*k0==N:central=dualprofile(rl,Z)
        r=s+L*cell(k0,N)
        z=profile(rl,*Z)
        Y=tuple(a.widen(8*step.hi) for a in Z)
        q=dualprofile(r,Y)
        for v in (q.j1,q.g1,q.z1): assert absmax(v.v)<8*B
        Y=tuple(a+I(0,step.hi)*v.v for a,v in zip(Z,(q.j1,q.g1,q.z1)))
        q=dualprofile(r,Y)
        Z=tuple(a+step*(d+step*e.d/2) for a,d,e in
                zip(Z,(z.j1,z.g1,z.z1),(q.j1,q.g1,q.z1)))
        yield q
    yield dualprofile(R,Z)

@lru_cache(None)
def prof(k0,N):
    if N==1<<DEPTH:
        return nodes[k0]
    assert N<1<<DEPTH
    L0=prof(k0*2,N*2)
    R0=prof(k0*2+1,N*2)
    return NS(**{k:Dual(hull(w.v,v.v),hull(w.d,v.d))
                 for k,w in vars(L0).items() if (v:=getattr(R0,k))})

def initial(x,y):
    Hc=rs*Cs/Ds*(x*x*uV-us*y*delta/(s*s))
    return (x*pV,Hc,x*J1,x*e1,zero),(P0,x*Hi,J0,e0,-1/us)

def coeff(z,x,y,M,dual=False):
    if dual:
        pair=Dual if dual is True else dual
        x,y,M=map(pair,(x,y,M))
    def Z(k):return getattr(z,k) if dual else getattr(z,k).v
    r,u,C,D,rho,G,Gp,Ga,A0,du,dC,dD,V=(Z(k) for k in ('r','u','C','D','rho','G','Gp','Ga','A0','du','dC','dD','V'))
    m=y*u*u+x*x*r*r
    Q=C/(D*D)*(y*V-x*x)
    wj=y*u/(rho*m)
    wh=x*r*r*D/(rho*C*m)
    alph=x*C/(u*D)
    th=G*c4/(u*C)
    b1=2*(u*du-C/r)/D
    b2=u*b1-du+2*u/r
    f0=du+u*b1
    t=G*M*rho*c4
    gap=Gp-1/C
    a=u*f0*y/m-u*du/C+u*A0*c4/D-u*t*gap/D
    h=x*r*r*D*f0/(C*m)
    ff=(-u*f0*y/m,-u*du-u*C*A0/D+u*t/D,rho*u*G/D-u*t*Ga/D)
    l=-u*du*ga/C-dD/D+b1-u*b2*y/m
    bb=x*C/D*(b2*y/m+A0*c4/D)-x*C*t*gap/(D*D)
    hh=(-x*C/D*b2*y/m,-x*(C/D)*(C/D)*A0+x*C*t/(D*D),
        x*rho*C*G/(D*D)-x*C*t*Ga/(D*D))
    q=pair(0) if dual else zero
    jrow=(th,q,-A0/u,-u*du,q)
    zf=rho*th*wj/u
    erow=(th*c4/C-zf-t*gap/(u*C),rho*th*wh/u,zf,-A0/u-th+t/(u*C),rho*G/(u*C)-t*Ga/(u*C))
    nr=wj/(u*u)
    nrow=(nr+M*gap/u,-wh/(u*u),-nr,-M/u,M*Ga/u)
    mat=((a,-h,*ff),(-bb,l,*[-v for v in hh]),jrow,erow,nrow)
    return Q,alph,mat

def hpos(Hr,Hi):
    """Positive Hermitian matrices by interval LDL* elimination."""
    n=len(Hr)
    for i in range(n):
        if Hr[i][i].lo<=0:return False
        inv=1/Hr[i][i]
        for k0 in range(i+1,n):
            a,b0=Hr[k0][i],Hi[k0][i]
            Hr[k0][k0]-=(sq(a)+sq(b0))*inv
            for j0 in range(i+1,k0):
                x,y=Hr[j0][i],Hi[j0][i]
                Hr[k0][j0]-=(a*x+b0*y)*inv
                Hi[k0][j0]-=(b0*x-a*y)*inv
    return True
def zeros(n):
    return [[zero]*n for i in range(n)]

def energy(x,y,M,gain):
    n,mode,*params=gain
    t=one/n
    g0,g1=initial(x,y)
    Xs=g0[1]*g1[0]-g0[0]*g1[1]
    W0=-g0[0]*g0[1]
    if mode=='X':
        D=list(map(f,params))
        s0=Xs-sum(D[i-2]*(sq(g0[i])+sq(t*g1[i])) for i in range(2,5))
        if s0.lo<=0:return False
        def chk(z,theta):
            Q,al,B0=coeff(z,x,y,M)
            if Q.lo<=0:return False
            kap=-B0[0][0]-B0[1][1]
            d=[d0*(1-theta) for d0 in D]
            E,S=zeros(5),zeros(5)
            E[0][0],E[1][1]=Q,one
            for i in range(2,5):
                a0=i-2
                E[i][i]=D[a0]/L-kap*d[a0]
                for j0 in range(2,i+1):
                    E[i][j0]-=d[a0]*B0[i][j0]+d[j0-2]*B0[j0][i]
                E[i][0]=-B0[i][0]*d[a0]*t
                E[i][1]=-B0[i][1]*d[a0]*t
                S[i][0]=B0[1][i]/2
                S[i][1]=-B0[0][i]/2
            return hpos(E,S)
    else:
        f0,alpha,et,dj,de,dv,ad,ap,ep,app,epp=map(f,params+[0]*(11-len(params)))
        Q0=Cs/(Ds*Ds)*(y*Vs-x*x)
        Y0=sq(g0[1])-Q0*sq(g0[0])
        if mode=='Y':
            if Y0.lo<=0:return False
            d0=f0*W0/Y0
        else:d0=f0
        D=[dj,de,dv]
        def make(z,theta):
            Q,al,B0=coeff(z,x,y,M,True)
            r=Dual(theta,one/L)
            d=(1+r*(r*(r*app+ap)-alpha))*d0
            eta=(r*(r*epp+ep)+et)*(d0/L)
            de=[(1-r*ad)*a for a in D]
            K=[[Dual(0)]*5 for i in range(5)]
            K[0][1]=-eta/2;K[1][0]=eta/2
            den=Q+al*al
            for i in range(2,5):
                z0=d*Q*B0[0][i]-B0[1][i]/2-B0[i][0]*de[i-2]
                z1=-B0[0][i]/2-d*B0[1][i]-B0[i][1]*de[i-2]
                K[0][i]=(-al*z0+Q*z1)/den
                K[1][i]=(-z0-al*z1)/den
                K[i][0],K[i][1]=-K[0][i],-K[1][i]
            return Q,d,eta,de,K,B0
        s0=(W0*(1-f0) if mode=='Y' else W0-d0*Y0)-sum(D[i-2]*sq(g0[i]) for i in range(2,5))
        if s0.lo<=0:return False
        Ks=make(z0,zero)[4]
        s1=d0*(Q0*sq(g1[0])-sq(g1[1]))-g1[0]*g1[1]-sum(D[i-2]*sq(g1[i]) for i in range(2,5))
        s1+=2*sum((g0[i]*g1[j0]-g0[j0]*g1[i])*Ks[i][j0].v for i in range(2) for j0 in range(i+1,5))
        if (s0+sq(t)*s1).lo<=0:return False
        _,dR,_,d,KR,_=make(nodes[-1],one)
        if min(w.v.lo for w in d)<=0:return False
        if (dR.v-sum(sq(KR[1][i].v*t)/d[i-2].v for i in range(2,5))).lo<=0:return False
        def chk(z,theta):
            Q,D,eta,de,K,B1=make(z,theta)
            A1=[[w.v for w in row] for row in B1]
            a,h,l,bb=A1[0][0],-A1[0][1],A1[1][1],-A1[1][0]
            r1=bb-Q.v*h
            d,et=D.v,eta.v
            kap=-a-l+2*d*r1
            E,S=zeros(5),zeros(5)
            E[0][0]=bb+d*Q.d+Q.v*(D.d+d*(a-l)+et+2*sq(d)*r1)
            E[1][1]=h+d*(a-l)-D.d+et-2*sq(d)*r1
            for i in range(2,5):
                E[i][i]=-de[i-2].d-kap*de[i-2].v
                for j0 in range(2,i+1):
                    E[i][j0]-=de[i-2].v*A1[i][j0]+de[j0-2].v*A1[j0][i]
            if min(E[i][i].lo for i in range(5))<=0:return False
            for i in range(1,5):
                for j0 in range(i):
                    dk=zero if mode=='Z' and i==1 else K[i][j0].d
                    S[i][j0]=(dk+kap*K[i][j0].v+
                        sum(K[i][r].v*A1[r][j0] for r in range(5) if i!=r and min(i,r)<2)
                        -sum(K[j0][r].v*A1[r][i] for r in range(5) if j0!=r and min(j0,r)<2))*(one if mode=='Z' else t)
            if mode=='Z':
                assert ep.lo==ep.hi==0
                val=-d0*epp/(L*L)
                c0=val/L+val*theta*(2*a+kap)
                def bound(l0,r0):
                    E0=[w[:] for w in E]
                    E0[0][0]+=l0*r0*c0
                    for i in range(1,5):
                        E0[i][0]+=A1[0][i]*val*theta*l0*r0
                    S0=[[v*((l0+r0)/2) for v in w] for w in S]
                    return hpos(E0,S0)
                def bern(l0,r0,k0):
                    if bound(l0,r0):return True
                    if not k0:return False
                    m0=(l0+r0)/2
                    return bound(m0,m0) and bern(l0,m0,k0-1) and bern(m0,r0,k0-1)
                return bound(zero,zero) and bound(t,t) and bern(zero,t,4)
            return hpos(E,S)
    # Stations at a common radius, on dyadic profile cells.
    def verify(k0,N):
        global hits
        hits+=1
        if chk(prof(k0,N),cell(k0,N)):return True
        if N>=(1024 if mode=='Z' else 64):return False
        return verify(k0*2,N*2) and verify(k0*2+1,N*2)
    return verify(0,1)

ev0=[12,'X','.95','2','2']
ev1=[16,'X','.4','5','8']
propagating=[40,'Y','.64','.8','-.4','.025','.30','.5','.90']
glance0=[200,'C','3.4','-.65','.60','.03','.4','.8','.75','0','.05']
hits=0
def prepare():
    global nodes
    prof.cache_clear()
    nodes=list(tubes())

def low(x,y,M,ns,imag,steps=1):
    # C=Re Y and D=n Im Y for displacement normalised to 1/n.
    # Equations C'=B C-A D, D'=B D+n² A C.
    C0,D0=initial(x,y)
    C0=list(C0);D0=[-v for v in D0]
    sc=max(1,ceildiv(ns.hi,B))
    h=L/steps
    n2=sq(ns)
    zz=lambda v:[-v[1],Q*v[0],-al*v[2],-al*v[3],-al*v[4]]
    def mv(y):return [sum(u*v for u,v in zip(w,y)) for w in T0]
    for i in range(steps):
        Q,al,T0=coeff(prof(i,steps),x,y,M)
        row=[one,mag(Q),mag(al),mag(al),mag(al)]
        op=h*I(max(sc*row[r].hi+sum(absmax(t) for t in T0[r]) for r in range(5)))
        norm_init=I(max(max(absmax(t) for t in C0),max(ceildiv(absmax(t),sc) for t in D0)))
        term=C0,D0
        c,d=C0,D0
        rem=norm_init
        for k0 in range(1,32):
            rem=rem*op/k0
            if rem.hi<10**9 and op.hi<=B*(k0+1)//2:break
            c0,d0=term
            ca,da=zz(c0),zz(d0)
            cb,db=mv(c0),mv(d0)
            cn=[h*(u-v)/k0 for u,v in zip(cb,da)]
            dn=[h*(u+n2*v)/k0 for u,v in zip(db,ca)]
            c=[u+v for u,v in zip(c,cn)]
            d=[u+v for u,v in zip(d,dn)]
            term=cn,dn
        else:return False
        C0=[v.widen(2*rem.hi) for v in c]
        D0=[v.widen(2*sc*rem.hi) for v in d]
    if imag is None:return C0[0],D0[0]
    return ((imag and (C0[0].hi<0 or C0[0].lo>0))
            or D0[0].lo>0 or D0[0].hi<0)

def length(a,b):
    return I(isqrt(absmax(a)**2+absmax(b)**2)+1)
def midpoint_err(x):
    return I((x.hi-x.lo+1)//2)
def mv(M,Y):
    return [sum(v*u for v,u in zip(row,Y)) for row in M]
def nonnegative_exp(A,Y,C=None):
    # Upper envelope of exp(A)Y + int_0^1 exp(tA) C dt
    op=I(max(sum(u.hi for u in row) for row in A))
    z=Y
    rem=I(max(v.hi for v in Y))
    for k0 in range(1,50):
        if C is not None and k0==1:
            w=[a+b for a,b in zip(mv(A,Y),C)]
            rem=I(max(v.hi for v in w))
        else:
            w=[v/k0 for v in mv(A,z0 if k0>1 else Y)]
            rem=rem*op/k0
        if rem.hi<10**10 and op.hi<=B*(k0+1)//2:
            return [hi(v+2*rem) for v in z]
        z=[hi(a+b) for a,b in zip(z,w)]
        z0=w
    raise ValueError('exponential majorant too large')
def center_step(A,Z,Re,Im):
    # Z stores the two nonzero acoustic entries and the material diagonal.
    op=I(max(sum(absmax(v) for v in row)+absmax(w) for row,w in zip(A,Z)))
    R0,T0=Re,Im
    rem=I(max(max(absmax(v) for v in Re),max(absmax(v) for v in Im)))
    def nr(V):
        return [Z[0]*V[1],Z[1]*V[0],Z[2]*V[2],Z[3]*V[3],Z[4]*V[4]]
    for k0 in range(1,50):
        rem=rem*op/k0
        if rem.hi<10**10 and op.hi<=B*(k0+1)//2:
            return [v.widen(2*rem.hi) for v in Re],[v.widen(2*rem.hi) for v in Im]
        a0,b0=nr(R0),nr(T0)
        R0,T0=[(a-b0i)/k0 for a,b0i in zip(mv(A,R0),b0)],[(a+b0i)/k0 for a,b0i in zip(mv(A,T0),a0)]
        Re=[x+y for x,y in zip(Re,R0)]
        Im=[x+y for x,y in zip(Im,T0)]
    raise ValueError('center exponential too large')
def moderate(y,M,n,steps):
    x=one
    c0,d0=initial(x,y)
    T0=[-z/n for z in d0]
    Re,Im=[mid(c) for c in c0],[mid(v) for v in T0]
    radius=[length(midpoint_err(a),midpoint_err(b)) for a,b in zip(c0,T0)]
    h=L/steps
    for i in range(steps):
        Q,al,T=coeff(prof(i,steps),x,y,M)
        Th=[[h*w for w in row] for row in T]
        Za=[-h*n,h*n*Q,-h*n*al,-h*n*al,-h*n*al]
        Ah=[[mid(w) for w in row] for row in Th]
        Ac=[mid(v) for v in Za]
        E=zeros(5);F=zeros(5)
        for a in range(5):
            for b0 in range(5):
                N=Za[a] if b0==[1,0,2,3,4][a] else zero
                E[a][b0]=I(max(0,Th[a][a].hi)) if a==b0 else length(Th[a][b0],N)
                F[a][b0]=length(midpoint_err(Th[a][b0]),midpoint_err(N))
        U0=nonnegative_exp(E,[length(a,b) for a,b in zip(Re,Im)])
        radius=nonnegative_exp(E,radius,mv(F,U0))
        Rr,Ir=center_step(Ah,Ac,Re,Im)
        Re=[mid(v) for v in Rr]
        Im=[mid(v) for v in Ir]
        radius=[hi(r+length(midpoint_err(a),midpoint_err(b))) for r,a,b in zip(radius,Rr,Ir)]
    lower=length(Re[0],Im[0]).lo-1
    return lower>radius[0].hi

def verify():
    """Rebuild the enclosures and check the entire stated parameter cover."""
    prepare()
    rows=[]
    def report(method,x,y,M,n0,n1,steps,count,tests):
        rows.append([method,str(x),str(y),str(M),n0,n1,steps,count,tests,'PASS'])
    allM=box(0,'3.9')
    def lowpass(ev,z1,sub,n0,n1):
        for u in grid(0,z1,sub):
            x,y=(u,one) if ev else (one,u)
            assert low(x,y,allM,box(n0,n1),not ev,2),(x,y,n0,n1)
        x,y=(box(0,z1),one) if ev else (one,box(0,z1))
        report('power',x,y,allM,n0,n1,2,sub,2*sub)
    lowpass(True,'.88',8,0,16)
    for n0,n1 in [(0,20),(20,30),(30,35),(35,40)]:
        lowpass(False,'1.30',13,n0,n1)
    for y1,y2,c,n0,n1,j0 in [
           ('1.15','1.30',2,40,90,8), ('1.15','1.2',3,90,200,16),
           ('1.15','1.177',3,200,320,16)]:
        count=0
        for y in grid(y1,y2,c):
            for n in grid(n0,n1,(n1-n0)//10):
                assert moderate(y,allM,n,j0),(y,n)
                count+=1
        report('disc',one,box(y1,y2),allM,n0,n1,j0,count,count*j0)
    def cert(z1,z2,c,g,m0=0,m1='3.9',mc=4):
        global hits
        hits=0
        ev=g[1]=='X'
        for u in grid(z1,z2,c):
            x,y=(u,one) if ev else (one,u)
            for M in grid(m0,m1,mc):
                assert energy(x,y,M,g),(str(x),str(y),str(M),g)
        x,y=(box(z1,z2),one) if ev else (one,box(z1,z2))
        report(g[1],x,y,box(m0,m1),g[0],'inf','dyadic',c*mc,hits)
    cert(0,'.79',4,ev0)
    cert('.79','.88',4,ev1)
    cert(0,'1.1',32,propagating)
    cert('1.1','1.15',8,propagating)
    cert('1.177','1.20',16,glance0)
    cert('1.20','1.30',4,[90,'C','1.5','-.5','1.5','.03','.4','.8','.75'])
    cert('1.15','1.1655',16,[200,'C','2.35','.7','-.37','.012','.22','.5','.8'],0,1,2)
    cert('1.1655','1.167',15,[320,'C','3.4','.85','-.77','.012','.22','.5','.8'],0,1,2)
    cert('1.167','1.1684',28,[320,'Z','3.45','-.6','.56','.012','.22','.5','.8',0,0,'-.32','-.99'],0,'.68',1)
    cert('1.167','1.1684',28,[320,'Z','3.62','-.68','.64','.012','.22','.5','.8',0,0,'-.2','-.71'],'.68',1,1)
    cert('1.1684','1.177',18,[200,'C','3.5','-.65','.62','.012','.22','.5','.8'],0,1,2)
    return rows

if __name__=='__main__':
    data=verify()
    dest=Path(__file__).resolve().parent/'data'/'angle_gain.tsv'
    dest.parent.mkdir(exist_ok=True)
    with dest.open('w',encoding='utf-8',newline='') as fp:
        writer=csv.writer(fp,delimiter='\t',lineterminator='\n')
        writer.writerow(['method','X','y','M','n_low','n_high','steps','parameter_boxes','radial_tests','status'])
        writer.writerows(data)
    print('Angular gain verified:',len(data),'rows,',sum(row[-3] for row in data),'boxes,',
          sum(row[-2] for row in data),'radial tests')
