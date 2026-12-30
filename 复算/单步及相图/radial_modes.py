"""A sign certificate for the radial determinant on a whole complex half-plane.

The shock can be anywhere on [1.225,1.25). Every real number used
for a decision is enclosed by scaled integers. See the section on the
radial spectrum of the eleven shocks for the positive comparison system.
"""
import csv
from pathlib import Path
from boxmath import B, I, frac as f, box, inlet, H, A, b
import many_example as many
import oxi_check as oxi
import enclose as ee

DATA=Path(__file__).resolve().parent/'data'
zero,one,c4,gamma=f(0),f(1),f('.4'),f('1.4')
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def absup(x):
    return I(max(-x.lo,x.hi))
def pos(x):
    return I(max(0,x.hi))
def upper(x):
    return I(x.hi)
def upper_text(v):
    h=v.hi
    return ('-' if h<0 else '')+f'{abs(h)//B}.{abs(h)%B:020d}'
def gas(r,j,E,g):
    d=(j*j-4*A*b*E).sqrt()
    u=2*b*E/(j+d)
    C=c4*(E-u*u/2); c=C.sqrt(); rho=2/(r*r*u)
    assert (c-u).lo>0
    up=(c4*g-2*C*u/r)/(C-u*u)
    div=up+2*u/r
    cp2=c4*(g/u-u*up); cp=cp2/(2*c)
    rhop=-rho*div/u
    pp=-rho*u*up
    return d,u,C,c,rho,up,div,cp2,cp,rhop,pp

def coeff(r,j,E,h,hx,O,clock,density):
    # h is heat per unit progress time a, with D_t a=rho**density.
    rho0=gas(r,j,E,zero)[4] if density else one
    g=rho0*h
    d,u,C,c,rho,up,div,cp2,cp,rhop,pp=gas(r,j,E,g)
    speed=u/(rho0*O)
    hp=clock*hx/speed
    gt=(density+1)*g
    b0=[-c4*rho*u/(c-u),c4*rho*u/(c+u),-c4*rho/C]
    db=[b0[0]*(-2/r-(cp-up)/(c-u)),b0[1]*(-2/r-(cp+up)/(c+u)),
        b0[2]*(-div/u-cp2/C)]
    am=1/(c-u); ap=1/(c+u); a0=-1/u
    delta=a0-am; D=[zero,-ap-am,delta]
    F=[1/(2*rho*c*u*u),-1/(2*rho*c*u*u),zero]
    K=[(c-u)/(2*rho*C*u),-(c+u)/(2*rho*C*u),zero]
    Kp=[K[0]*((cp-up)/(c-u)+2/r-cp2/C),
        K[1]*((cp+up)/(c+u)+2/r-cp2/C),zero]
    Ft=[zero,zero,density/u]
    if density:
        F=[1/(2*C*u)+1/(2*c*u*u),1/(2*C*u)-1/(2*c*u*u),zero]
        ka=(C-u*u)/(2*C*c*u)
        kp=ka*((cp2-2*u*up)/(C-u*u)-3*cp/c-up/u)
        K=[ka,-ka,zero]
        Kp=[kp,-kp,zero]
    def bz(jj):
        P=f(1,2) if jj!=2 else zero
        w=(jj*2-1)/(2*rho*c) if jj!=2 else zero
        q=P/C+(one if jj==2 else zero)
        return [sig*(rhop*c+rho*cp)*w+iv*(-gamma*div*P+
                rho*((u-sig*c)*up-2*C/r)*w+(c4*gt+sig*c*pp/rho)*q)
                for sig,iv in ((-1,-am),(1,ap))]+[
                ((-rhop+pp/C)*w+gamma*div*P/C-(div+c4*gt/C)*q)/u+cp2*P/(C*C)]
    bz0=list(zip(*(bz(i) for i in range(3))))
    Fa=[v+w for v,w in zip(F,Ft)]
    Bs=[[bz0[i][j]-b0[i]*h*Fa[j] for j in range(3)] for i in range(3)]
    Cs=[(dot(Bs[i],b0)-db[i])*h for i in range(3)]
    M=[Bs[i]+[Cs[i]] for i in range(3)]+[Fa+[dot(Fa,b0)*h]]
    bt=[zero,zero,b0[2]]; dbt=[zero,zero,db[2]]
    BB=[[bz0[i][j]-(b0[i]*F[j]+bt[i]*Ft[j])*h for j in range(3)] for i in range(3)]
    CC=[(dot(BB[i],b0)-db[i])*h for i in range(3)]
    CT=[(dot(BB[i],bt)-dbt[i])*h+(b0[i]-bt[i])*hp for i in range(3)]
    QQ=[(D[i]-delta)*b0[i]*h for i in range(3)]
    LL=dot(F,b0)*h; LT=dot(Ft,b0)*h
    W=[[BB[i][j]+QQ[i]*K[j] for j in range(3)]+[CC[i],CT[i],QQ[i]]
       for i in range(3)]+[F+[LL,zero,zero],Ft+[LT,LT,zero],
       [-Kp[j]-dot(K,[BB[i][j] for i in range(3)]) for j in range(3)]+[-dot(K,CC),-dot(K,CT),zero]]
    return speed,j-u,M,W,D,K,b0,Ft

def start(s,E,h,hx,O,clock,density):
    U,j=inlet(s)
    d,u,C,c,rho,*_=gas(s,j,E,zero)
    rho0=rho if density else one
    G=rho0*h
    jp=2*(j-U)/s; Fr=2*(j-u)/s
    w=-u*(jp-Fr)/d-b*G/(u*d)
    P=2/(s*s)*(jp-Fr-w); q=-rho*w/u; nu=-rho0/u
    pV=-4*(2/(s*s))/f('2.4')
    cm=(9-U*U)/5; uV=2*(1+cm/(U*U))/f('2.4')
    den=c4*U*U+2*cm
    rV=-4*f('2.4')*(2/(s*s))*cm/(den*den)
    dd=[pV-rho*c*uV,pV+rho*c*uV,rV-pV/C]
    assert dd[0].hi<0
    _,_,_,_,_,K,b0,_=coeff(s,j,E,h,hx,O,clock,density)
    Z=[P-rho*c*w,P+rho*c*w,q-P/C]
    x0=[Z[i]-b0[i]*h*nu for i in range(3)]+[nu]
    z=[zero,absup(dd[1]),absup(dd[2]),zero,zero,absup(nu-dot(K,dd))]
    return j,x0,z,dd[0]

def enclose(X,s,fn,clock,n,density=0):
    j,x,z,dm=start(s,*fn(zero),clock,density)
    r=s
    worst=zero
    for i in range(n):
        phase=I((i*X.lo)//n,-(-((i+1)*X.hi)//n))
        E,h,hx,O=fn(phase)
        lim=3 if density else 1
        dt=X/(n*clock)
        rr=I(r.lo,r.hi+lim*dt.hi+1)
        jj=I(j.lo,j.hi+4*lim*dt.hi+1)
        speed,W,M,Dm,D,K,b0,Ft=coeff(rr,jj,E,h,hx,O,clock,density)
        assert speed.hi<lim*B and (2*speed*W/rr).hi<4*lim*B and W.lo>0
        dr=dt*speed
        r=r+dr; j=j+dr*(2*W/rr)
        # Static variation on the complete cell. The strict inclusion
        # validates the first tube. Picard images then sharpen the box.
        wide=[v.widen(B//2) for v in x]
        for k in range(2):
            dx=[dr*dot(row,wide) for row in M]
            if not k: assert all(absup(m).hi<B//2 for m in dx),(i,display(dx))
            wide=[v+I(min(0,m.lo),max(0,m.hi)) for v,m in zip(x,dx)]
        x=[v+m for v,m in zip(x,dx)]
        delta=D[2]
        Z03=wide[2]+b0[2]*h*wide[3]
        src=[D[i]*wide[i] for i in range(3)]+[delta*wide[3],zero,
             -delta*dot(K,wide[:3])+Ft[2]*Z03]
        forcing=[absup(t+row[0]*dm) for t,row in zip(src,Dm)]
        T=[[pos(d) if i==j else absup(d) for j,d in enumerate(row)]
           for i,row in enumerate(Dm)]
        # Monotone upper comparison. Use a supersolution within each
        # complete cell, then take the Picard image three times.
        v=[I(q.hi+B//2) for q in z]
        for k in range(3):
            w=[upper(a+dr*(dot(row,v)+t)) for a,row,t in zip(z,T,forcing)]
            if not k: assert all(a.hi<bb.lo for a,bb in zip(w,v)),(i,display(w))
            v=w
        z=v
        err=z[0]+z[1]+absup((b0[0]+b0[1])*h)*z[3]
        if err.hi>worst.hi:worst=upper(err)
    return z,worst,dm,r

def chain(x):
    h,g=many.profiles(x,1)
    return h,3600*g,zero,one
def par(x):
    E,g,_=ee.chem(x,True)
    return E,g,zero,one
def ser(x):
    E,g,_=ee.chem(x,False)
    return E,g,zero,one
def shared(x):
    h,o=oxi.profiles(x,2)
    return h[0],2900*o[0]*h[1],2900*(o[1]*h[1]+2*o[0]*h[2]),o[0]
def mixture(x):
    z=ee.expneg(x)
    O=(1+3*z-z*z)/4
    Op=(-3*z+2*z*z)/4
    E,g,gp=ee.chem(x,False)
    return E,3*O*g/4,3*(Op*g+O*gp)/4,O
def main():
    # The integration continues beyond the physical outlet if needed.
    # The comparison error is checked on every intermediate phase cell.
    if not __debug__: raise RuntimeError("Assertions must be enabled.")
    rows=[]
    for fn,k,X,n,p,a,bnd,budget in [
            (chain,3600,128,640,0,'1.225','1.23','1.92'),
            (chain,3600,128,640,0,'1.23','1.25','2.24'),
            (ser,120,5,480,0,'1.225','1.25','2.12'),
            (par,120,5,480,0,'1.225','1.25','3.02'),
            (mixture,90,3,960,1,'1.225','1.25','2.35'),
            (shared,2900,120,1200,1,'1.225','1.25','3.08')]:
        z,err,dm,r=enclose(f(X),box(a,bnd),fn,k,n,p)
        assert r.lo>f('1.25').hi and err.hi<f(budget).lo
        assert dm.hi<f('-4.52').lo
        print(fn.__name__,a,bnd,'error <=',upper_text(err),'d_minus',str(dm),'r_end',str(r),flush=True)
        rows.append([fn.__name__,p,k,X,n,a,bnd,upper_text(err),upper_text(dm),
                     upper_text(I(r.lo))]+[upper_text(t) for t in z])
    DATA.mkdir(exist_ok=True)
    with (DATA/'radial_modes.tsv').open('w',encoding='ascii',newline='') as fp:
        out=csv.writer(fp,delimiter='\t',lineterminator='\n')
        out.writerow('network p k phase_cap steps s_lo s_hi error_hi dminus_hi r_end_lo Y1 Y2 Y3 N_A N_T U'.split())
        out.writerows(rows)
if __name__=='__main__': main()
