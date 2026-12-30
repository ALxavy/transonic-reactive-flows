"""Enclose the radial solution, angular signal and its fixed-r s derivative.
All asserted bounds use outward-rounded integers. No floating point arithmetic.
j,x = momentum parameter and kinetic phase; b0,e0 = radial B and eta.
c,e,m,v = C,eta,M,v. A dot denotes d/ds with physical r fixed.
"""
from boxmath import I,frac as f,box,B,A,b,H,R,inlet
from math import factorial
zero,one=f(0),f(1)
K=f(120)
gamma=f(7,5)
qh,ql=f(36,100),f(4,100)
gh,gl=K*2*qh,K*ql
pstar=f('2.331')
def mag(y):return max(-y.lo,y.hi)
def inside(x,lo,hi):
    assert f(lo).hi < x.lo <= x.hi < f(hi).lo,(str(x),lo,hi)
def expneg(x):
    # e^(-x) = (exp(x/16))^(-16).
    # Remainder at |x/16|<=1/2 after order 17 <2*(1/2)^18/18!,
    # below one unit in the last place. exp is monotone.
    assert mag(x)<=8*B
    def point(n):
        v=n//16; w=-(-n//16)
        l=h=B
        for j in range(17,0,-1):
            if v>=0:
                l,h=B+v*l//(j*B), B-(-w*h//(j*B))
            elif w<=0:
                l,h=B+v*h//(j*B), B-(-w*l//(j*B))
            else:
                l,h=B+v*h//(j*B), B-(-w*h//(j*B))
        t=1/I(l-1,h+1)
        for j in range(4): t=t*t
        return t
    return I(point(x.hi).lo,point(x.lo).hi)
def chem(x,par=False):
    z=expneg(x)
    if isinstance(par,I): # general series, 0 < alpha < 1
        assert 0<par.lo<=par.hi<B
        yb=(expneg(par*x)-z)/(1-par)
        return (H+ql*(1-z)+qh*(1-z-yb),gl*z+K*qh*par*yb,
                -gl*z+K*qh*par*(z-par*yb))
    if par:
        return H+ql*(1-z)+qh*(1-z*z),z*(gl+gh*z),-z*(gl+2*gh*z)
    return H+ql*(1-z)+qh*(1-z)*(1-z),z*(gl+gh*(1-z)),z*(2*gh*z-gl-gh)
def state(j,Hs):
    d=(j*j-4*A*b*Hs).sqrt()
    u=2*b*Hs/(j+d)
    return u,j-u,d
def start_state(s,n):
    U,j=inlet(s)
    if n==2: return j,zero
    jp=2*(j-U)/s
    u,W,d=state(j,H)
    v=(U-u)/s
    X=(j,zero,jp,one)
    if n==4: return X
    X+=(jp,one,zero,v)
    if n==8:return X
    return X
def base(r,X,par):
    j,x=X[:2]
    Hs,g,gx=chem(x,par)
    u,w,d=state(j,Hs)
    F=2*w/r
    wj=1+u/d
    Z=b*g/(u*d)-wj*F
    a=2*b*u/(r*d)
    D=u*w/d
    L=(F*w-b*g/u)/d
    return u,w,d,F,wj,g,gx,a,Z,D,L
def variation(r,z,j1,H1,g1,radial=False):
    # Directional derivative of base. radial=True: d/dr, otherwise d/ds |r.
    u,w,d,F,wj,g,gx,a,Z,D,L=z
    u1=(b*H1-u*j1)/d
    w1=j1-u1
    d1=j1-2*A*u1
    F1=2*w1/r
    a1=2*b*(u1-u*d1/d)/(r*d)
    if radial:
        F1-=F/r
        a1-=a/r
    wj1=(u1-u*d1/d)/d
    Z1=b*(g1-g*(u1/u+d1/d))/(u*d)-wj1*F-wj*F1
    D1=(u1*w+u*w1-D*d1)/d
    L1=(F1*w+F*w1-b*(g1-g*u1/u)/u-L*d1)/d
    return u1,w1,d1,F1,wj1,a1,Z1,D1,L1
def deriv(r,z,X,mu):
    u,w,d,F,wj,g,gx,a,Z,D,L=z
    Y=(F,K/u)
    if len(X)==2:return Y
    b0,e0=X[2:4]
    Y+=(a*b0-F*e0/r,-b0/d)
    if len(X)==4:return Y
    c,e,m,v=X[4:8]
    pi=wj*c+Z*e-D*m
    Y+=(a*c-F*e/r+L*m,(w*m-c)/d,mu*v/(r*u),-(v+pi)/r)
    if len(X)==12:
        z1=variation(r,z,b0-F*e0,-g*e0/u,-K*gx*e0/u)
        Y+=angular_diff(r,z,z1,X,Y,mu,X[8:],False)[0]
    return Y
def angular_diff(r,z,z1,X,Y,mu,dX,radial):
    u,w,d,F,wj,g,gx,a,Z,D,L=z
    u1,w1,d1,F1,wj1,a1,Z1,D1,L1=z1
    c,e,m,v=X[4:8]
    c1,e1,m1,v1=dX
    pi1=wj1*c+wj*c1+Z1*e+Z*e1-D1*m-D*m1
    dc=a1*c+a*c1-(F1*e+F*e1)/r+L1*m+L*m1
    de=(w1*m+w*m1-c1-Y[5]*d1)/d
    dm=mu*(v1-v*u1/u)/(r*u)
    dv=-(v1+pi1)/r
    if radial:
        dc+=F*e/(r*r)
        dm-=Y[6]/r
        dv-=Y[7]/r
    return (dc,de,dm,dv),pi1
def accel(r,z,X,Y,mu,n):
    u,w,d,F,wj,g,gx,a,Z,D,L=z
    if n==2:
        u1=(b*g/u-u*F)/d
        return ((2*(F-u1)-F)/r,-K*u1/(u*u))
    z1=variation(r,z,F,g/u,gx*K/u,True)
    u1,w1,d1,F1,wj1,a1,Z1,D1,L1=z1
    b0,e0=X[2:4]
    Q=(F1,-K*u1/(u*u),a1*b0+a*Y[2]-(F1*e0+F*Y[3])/r+F*e0/(r*r),-(Y[2]+Y[3]*d1)/d)
    if n==4:return Q
    return Q+angular_diff(r,z,z1,X,Y,mu,Y[4:8],True)[0]
def integrate(s,mu=zero,n=2,N=64,par=False,stats=False):
    assert n in (2,4,8,12)
    X=start_state(s,n)
    if n==12:
        up,j=inlet(s)
        z=base(s,X,par)
        u,w,d,F,wj,g,gx,a,Z,D,L=z
        Y=deriv(s,z,X,mu)
        c2=(9-up*up)/5
        ups=2*up*c2/(s*(up*up-c2))
        jp=X[2]
        X+=((jp-2*ups)/s-Y[4],-Y[5],-Y[6],(ups+u*jp/d+wj*jp+Z)/s)
    dt=(R-s)/N
    assert dt.lo>=0
    # Componentwise Picard enclosure. Enlarge only on failure.
    C=(4,220,4,1,300,40,2200,60,40000,4000,40000,20000)[:n]
    for i in range(N):
        # Monotone endpoints at i/N, (i+1)/N, including parameter boxes.
        r=(s*(N-i)+R*i)/N
        rr=I(r.lo,((s*(N-i-1)+R*(i+1))/N).hi)
        for attempt in range(12):
            T=tuple(x.widen(dt.hi*c+1) for x,c in zip(X,C))
            z=base(rr,T,par)
            Y=deriv(rr,z,T,mu)
            if all(mag(y)<c*B for y,c in zip(Y,C)):break
            C=tuple(c if mag(y)<c*B else 2*(mag(y)//B+1) for y,c in zip(Y,C))
        else:raise ValueError(('Picard',str(s),i,C))
        nb=min(n,8)
        A2=accel(rr,z,T,Y,mu,nb)
        Y0=deriv(r,base(r,X,par),X[:nb],mu)
        slopes=tuple(y+dt*a/2 for y,a in zip(Y0,A2))+Y[nb:]
        X=tuple(x+dt*y for x,y in zip(X,slopes))
    z=base(R,X,par)
    u,w,d,F,wj,g,gx,a,Z,D,L=z
    P=2*w/(R*R)
    out=[P,X[1]]
    if n>=4:
        b0,e0=X[2:4]
        out.append(2*(wj*b0+Z*e0)/(R*R))
    if n>=8:
        c,e,m,v=X[4:8]
        out.append(2*(wj*c+Z*e-D*m)/(R*R))
    if n==12:
        z1=variation(R,z,b0-F*e0,-g*e0/u,-K*gx*e0/u)
        pi1=angular_diff(R,z,z1,X,deriv(R,z,X[:8],mu),mu,X[8:],False)[1]
        out.append(2*pi1/(R*R))
    if stats:print('step bounds',C)
    return out
