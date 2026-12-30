"""Enclosures for the critical oblique sector.
Only boxmath and angle_gain are needed. All proof tests use exact
integer endpoints with outward rounding.
"""
import angle_gain as gas
from boxmath import I, B, frac as f, box, ceildiv
from angle_gain import s,R,L,one,zero,absmax,mag,hull,hi,sq
from math import comb
from types import SimpleNamespace as NS
import csv
from pathlib import Path

def val(v):return v if isinstance(v,I) else I(v*B)

class Jet:
    """Ordinary Taylor coefficients with interval entries."""
    order=3
    __slots__=('c',)
    def __init__(self,v):
        self.c=v if isinstance(v,list) else [val(v)]+[zero]*self.order
    def __getitem__(self,k):return self.c[k]
    def __add__(a,b):
        if type(b)==Jet:return Jet([v+w for v,w in zip(a.c,b.c)])
        return Jet([a.c[0]+b]+a.c[1:])
    __radd__=__add__
    def __neg__(a):return Jet([-x for x in a.c])
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        if type(b)!=Jet:return Jet([v*b for v in a.c])
        return Jet([sum(v*w for v,w in zip(a.c,b.c[i::-1])) for i in range(a.order+1)])
    __rmul__=__mul__
    def __truediv__(a,b):
        if type(b)!=Jet:return Jet([v/b for v in a.c])
        res=[];inv=1/b.c[0]
        for i,v in enumerate(a.c):
            res.append((v-sum(x*y for x,y in zip(res,b.c[i:0:-1])))*inv)
        return Jet(res)
    def __rtruediv__(a,b):return Jet(b)/a
    def sqrt(a):
        root=[a.c[0].sqrt()]
        den=1/(2*root[0])
        for i,v in enumerate(a.c[1:],start=1):
            root.append((v-sum(x*y for x,y in zip(root[1:],root[i-1:0:-1])))*den)
        return Jet(root)
    def derivative(a):
        return Jet([x*j for j,x in enumerate(a.c[1:],start=1)]+[zero])

def radial(g,N=3):
    r0,J0,h0,b0=(getattr(g,k).v for k in ('r','J','G','beta'))
    r,J,h,beta=[Jet(x) for x in ([r0,one],[J0],[h0],[b0])]
    r.c.extend([zero]*(N-1))
    for i in range(N):
        Jet.order=i
        q=gas.profile(Jet(r.c[:i+1]),J,h,beta)
        for v,rhs in zip((J,h,beta),(q.j1,q.g1,q.z1)):
            v.c.append(rhs[i]/(i+1))
    Jet.order=N
    return gas.profile(r,J,h,beta)

def mul(A,D):
    cols=list(zip(*D))
    return [[sum((x*y for x,y in zip(row,col) if not (x==0 or y==0)),Jet(0))
             for col in cols] for row in A]
def add(A,D):
    return [[x+y for x,y in zip(row,col)] for row,col in zip(A,D)]
def neg(A):
    return [[-x for x in row] for row in A]
def deriv(A):
    return [[v.derivative() for v in row] for row in A]

def solve(K,Q,alpha):
    # R=K+[S,A] lies in the chosen diagonal block form.
    T=[[Jet(0)]*5 for _ in range(5)]
    R=[[Jet(0)]*5 for _ in range(5)]
    den=Q+alpha*alpha
    T[0][0]=K[0][1]/2
    T[1][1]=-T[0][0]
    T[1][0]=(K[1][1]-K[0][0])/2
    for i in (2,3,4):
        T[0][i]=(alpha*K[0][i]+K[1][i])/den
        T[1][i]=(-Q*K[0][i]+alpha*K[1][i])/den
        T[i][0]=(-K[i][0]*alpha+Q*K[i][1])/den
        T[i][1]=(-K[i][0]-alpha*K[i][1])/den
        R[i][2:]=K[i][2:]
    R[0][0]=R[1][1]=(K[0][0]+K[1][1])/2
    R[1][0]=K[1][0]-Q*K[0][1]
    return T,R

def normal(z,y,m):
    Q,alpha,BB=gas.coeff(z,one,y,m,Jet)
    R=[];S=[]
    C=BB
    for i in range(3):
        U,V=solve(C,Q,alpha)
        S.append(U);R.append(V)
        C=add(deriv(U),mul(U,BB))
        for k in range(i+1):
            C=add(C,neg(mul(R[k],S[i-k])))
    C4=add(mul(R[1],S[2]),mul(R[2],S[1]))
    C5=mul(R[2],S[2])
    return NS(**locals())

def norm2(A):
    return hi(sum(sum(sq(x) for x in row) for row in A)+I(1)).sqrt()
def rownorm(A,i,limits=None):
    v=A[i] if limits is None else A[i][limits[0]:limits[1]]
    return hi(sum(sq(x) for x in v)+I(1)).sqrt()
def vecmul(A,v):
    return [sum(u*w for u,w in zip(row,v)) for row in A]
def out(M):
    return [[x[0] for x in row] for row in M]
def invmatbound(n0):
    t=one/n0
    def bounds(z):
        S1,S2,S3=map(out,z.S)
        R0,R1,R2=map(out,z.R)
        C,C4,C5=map(out,(z.C,z.C4,z.C5))
        # Bounds on the normal form coefficients and the remainder.
        phi1=z.R[1][1][0]
        phi2=z.R[2][1][0]
        c=norm2(C)+t*norm2(C4)+t*t*norm2(C5)
        u=norm2(S1)+t*norm2(S2)+t*t*norm2(S3)
        k=c/(1-t*u)
        sh=rownorm(S1,0,(2,5))+t*rownorm(S2,0,(2,5))+t*t*rownorm(S3,0,(2,5))
        sa=rownorm(S1,0,(0,1))+t*rownorm(S2,0,(0,1))+t*t*rownorm(S3,0,(0,1))
        sd=rownorm(S1,1,(0,1))+t*rownorm(S2,1,(0,1))+t*t*rownorm(S3,1,(0,1))
        def dt(A):
            cols=[row[2:] for row in A[2:]]
            return norm2(cols)+mag(A[0][0])
        m=dt(R0)+t*dt(R1)+t*t*dt(R2)
        return dict(T=u,K=k,S=sh,Sa=sa,Sd=sd,Dt=m,V=phi1[0],Vp=phi1[1],B2=phi2[0],Q=z.Q[0],Qp=z.Q[1],B=R0[1][0])
    return bounds
def traces(z,y):
    g,j=gas.initial(one,y)
    S1,S2,S3=map(out,z.S)
    V1=[x+v for x,v in zip(j,vecmul(S1,g))]
    V2=[x+v for x,v in zip(vecmul(S1,j),vecmul(S2,g))]
    V3=[x+v for x,v in zip(vecmul(S2,j),vecmul(S3,g))]
    V4=vecmul(S3,j)
    # Z_i=g_i+tau V1_i+tau^2 V2_i+tau^3 V3_i+tau^4 V4_i
    t=box('0','0.000009765625')
    m=[-x+t*y0 for x,y0 in zip(V2,V4)]
    v=[x-t*y0 for x,y0 in zip(V1,V3)]
    re=[x+t*w for x,w in zip(g,m)]
    W0=-g[0]*g[1]
    X0=sq(g[1])-z.Q[0]*sq(g[0])
    U=v[0]*re[1]-v[1]*re[0]
    w1=-m[0]*g[1]-m[1]*re[0]-v[0]*v[1]
    a1=m[0]*(g[0]+re[0])+sq(v[0])
    h1=m[1]*(g[1]+re[1])+sq(v[1])
    Pr2=sq(re[0])+t*sq(v[0])
    y1=h1-z.Q[0]*a1+z.R[1][1][0][0]*Pr2
    X=X0+t*y1
    E=sum(sq(a)+t*sq(e) for a,e in zip(re[2:],v[2:]))
    return dict(W0=W0,X0=X0,W1=w1,X1=y1,Zt2=E,P2=Pr2,U=U,X=X)
def gathering(rd,d):
    for k,x in d.items():
        rd[k]=hull(rd[k],x) if k in rd else x
def display(rd):
    print('\n'.join(k+' '+str(a) for k,a in rd.items()))
def test(cells=8,ys=2,ms=4):
    gas.prepare()
    bounds=invmatbound(320);whole={};left={}
    for i in range(-1,cells):
        z=radial(gas.z0 if i<0 else gas.prof(i,cells))
        for y in gas.grid('1.15','1.177',ys):
            for m in gas.grid('1','3.9',ms):
                a=normal(z,y,m)
                if i<0:gathering(left,traces(a,y))
                else:gathering(whole,bounds(a))
    return whole,left

# Taylor-to-Bernstein enclosure on 0 <= theta <= 1.
def bern(a,bar,N):
    q=[]
    for j in range(N+1):
        v=bar[j] if j==N else a[j]
        for _ in range(j):v=v*L/2
        q.append(v)
    return [sum(q[j]*sum(((-1)**(j-i))*comb(k,i)*comb(N-k,j-i)
                          for i in range(j+1))/comb(N,j) for j in range(N+1))
            for k in range(N+1)]

YM=f('1.16794')
MM=f('3.8988375')
def shape(z):
    Q,_,arr=gas.coeff(z,one,YM,MM,Jet)
    Qy=z.C/(z.D*z.r*z.r)
    C=arr[1][0]-Q*arr[0][1]
    return dict(Q=Q,Qy=Qy,V=Q.derivative(),Vy=Qy.derivative(),C=C)
def shapes(N=12):
    x=shape(radial(gas.central,N+1))
    z=shape(radial(gas.prof(0,1),N+1))
    return {k:bern(a,z[k],N) for k,a in x.items()}
def flux_primitive(y,m,z):
    Q,al,arr=gas.coeff(z,one,y,m,True)
    dr=z.du-z.u/z.r
    m0=z.u*z.u*y+z.r*z.r
    dB=z.C*z.r*z.r*dr*2/(z.D*m0*m0)
    C=arr[1][0]-Q*arr[0][1]
    Cw=z.rho*z.G*z.C*(z.Gp-1/z.C)*gas.c4/(z.D*z.D)
    return dict(dB=dB.v,ratio=(Cw/C).d,C=C.v,Cw=Cw.v)

def primitive_test(N,ys=2):
    rd={}
    for i in range(N):
        for y in gas.grid('1.15','1.177',ys):
            gathering(rd,flux_primitive(y,MM,gas.prof(i,N)))
    return rd

def dmax(y):
    g,j=gas.initial(one,y)
    Q=gas.Cs/(gas.Ds*gas.Ds)*(y*gas.Vs-1)
    assert (sq(g[1])+Q*sq(g[0])).lo>0 and g[1].lo>0
    return (-g[0]*g[1])/(sq(g[1])-Q*sq(g[0]))
