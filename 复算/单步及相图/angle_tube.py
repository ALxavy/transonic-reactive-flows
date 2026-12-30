"""Open tube verification for the oblique threshold.
The scripts in this directory are standard-library integer interval tests.
"""
import angle_gain as gas
from boxmath import I,B,b,R,frac as f,box,inlet
from angle_gain import zero,one,c4,sq,mag,absmax,hull,Dual
from types import SimpleNamespace as NS

def reset(s):
    """Recompute the complete upstream and static data on a radius bracket."""
    L=R-s
    U,j=inlet(s)
    Jp=2*(j-U)/s
    Cminus=(9-U*U)/5
    den=c4*U*U+2*Cminus
    pV=-8/(f('2.4')*s*s)
    uV=2*(1+Cminus/(U*U))/f('2.4')
    rhoV=-8*f('2.4')*Cminus/(s*s*den*den)
    z0=gas.dualprofile(s,(j,one,Jp))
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
    for k,v in list(locals().items()):
        if hasattr(gas,k):setattr(gas,k,v)

def du0():
    return 2*gas.U*gas.Cminus/(gas.s*(gas.U*gas.U-gas.Cminus))
def fields(g,sens,rate):
    h=[Dual(x.v,w+y.v*rate) for x,w,y in zip((g.J,g.G,g.beta),sens,(g.j1,g.g1,g.z1))]
    return gas.profile(Dual(g.r.v,rate),*h)
def propagation(npart=2048):
    # Fixed physical r derivatives of J, h, beta with respect to s.
    assert gas.DEPTH==11
    z=gas.z0
    x=(gas.Jp-z.j1.v,-z.g1.v,(gas.Jp-2*du0())/gas.s-z.z1.v)
    step=gas.L/npart
    X=[]
    for k in range(npart):
        g=gas.prof(k,npart)
        y=[v.widen(100*step.hi) for v in x]
        h=fields(g,y,zero)
        t=[j.d for j in (h.j1,h.g1,h.z1)]
        assert all(absmax(v)<100*B for v in t)
        y=[v+I(0,step.hi)*d for v,d in zip(x,t)]
        h=fields(g,y,zero)
        t=[j.d for j in (h.j1,h.g1,h.z1)]
        x=[v+step*d for v,d in zip(x,t)]
        X.append(fields(g,y,gas.cell(npart-k-1,npart)))
    X.append(fields(gas.nodes[-1],x,zero))
    return X

def angular(g,y,m):
    C,u,r,D=g.C,g.u,g.r,g.D
    A=u*u*y+r*r
    Q=C/(D*D)*(g.V*y-1)
    p=Q*(g.dC/C-g.dD*2/D)+y*C*g.dV/(D*D)
    b1=(u*g.du-C/r)*2/D
    b2=u*b1-g.du+u*2/r
    f0=g.du+u*b1
    bc=C/D*(b2*y/A+g.A0*c4/D)
    h=r*r*D*f0/(C*A)
    bw=C*g.rho*g.G*(g.Gp-1/C)*c4/(D*D)
    b=-bc+h*Q+bw*m
    return NS(**locals())

def begin(Y):
    X=Dual(gas.s,one); U=Dual(gas.U,du0());us=3/(2*U)
    Cs=(9-us*us)/5
    Ds=Cs-us*us
    rho=2/(X*X*us)
    vs=Cs/(Ds*Ds)*(1-Ds*Y/(X*X))
    pV=-8/(X*X*f('2.4'))
    uV=(1+(9-U*U)/(5*U*U))*2/f('2.4')
    h0=rho*Cs/Ds*(uV-us*Y*(U-us)/(X*X))
    v=-pV*vs.sqrt()/h0
    d=(-pV)*h0/(h0*h0+pV*pV*vs)
    return NS(**locals())

def threshold(X,mm=box('3.80','4.0')):
    npart=len(X)-1
    yc=1/X[-1].V
    u0=begin(yc)
    dloss=2*u0.v.d/(1-sq(u0.v.v))
    basis=Dual(gas.L,-one)
    pm,ps=0,0
    for i,u in enumerate(X[-2::-1]):
        zz=angular(u,yc,mm)
        if not i:
            pb=zz.p
            allp=pb
        else:
            pnext=(pb*i+zz.p)/(i+1)
            allp=Dual(hull(pb.v,pnext.v),hull(pb.d,pnext.d))
            pb=pnext
        d=2*one/npart/((f(i,npart).sqrt() if i else zero)+f(i+1,npart).sqrt())
        term=basis.sqrt()/allp.sqrt()
        ps+=d*(term*zz.b).d
        pm+=d*term.v*zz.bw.v
    slope=(dloss-ps)/pm
    return yc,dloss,ps,pm,slope

def envelope(X,width):
    # Derivative estimates along a moving critical angular coordinate.
    yref=box('1.167940312','1.167940314')
    yc,loss,is_,im,dm=threshold(X)
    assert yc.d.lo>0 and yc.d.hi<f('1.7').lo
    assert 280*B<dm.lo<=dm.hi<380*B
    assert im.lo>f('.3').hi
    ma=box('3.8988374','3.8988375').widen(380*width.hi)
    assert ma.lo>f('3.898').hi and ma.hi<f('3.9').lo
    ccrit=yref.widen((f('1.7')*width).hi)
    mm=Dual(ma,dm)
    yy=Dual(box('1.14999','1.17701'),yc.d)
    mR=X[-1].C/(X[-1].D*X[-1].r*X[-1].r)
    assert absmax(mR.d)<B
    dmap=begin(yy).d
    assert absmax(dmap.d)<100*B
    md=mb=mq=0
    for t in X:
        a=angular(t,yy,mm)
        md=max(md,absmax(a.p.d))
        mb=max(mb,absmax(a.b.d))
        mq=max(mq,absmax(a.p.v-gas.L*a.p.d))
    assert md<8*B and mb<85*B and mq<f('.7').lo
    return dict(dYc=yc.d,dLoss=loss,dI=is_,dIM=im,dM=dm,MA=ma,Yc=ccrit,
                p_bound=I(md),b_bound=I(mb),q_bound=I(mq))

def moved_witness(row,sh,width,baseL,full):
    a,b,n0,n1,N,depth,pp,hh=row
    a=f(a) if a!='1.15' else f('1.149995')
    b=f(b) if b!='1.177' else f('1.177005')
    assert len(pp)==len(hh)==N*(depth+1)+1
    fm=7 if n0<=5000 else 25
    ratio=baseL/gas.L
    assert min(pp)>=0 and max(pp)<=fm*full.SCALE
    assert hh[0]>=0
    assert max(map(abs,hh))*10*ratio.hi<=9*n0*full.SCALE*B
    assert pp[-1]*100>=35*full.SCALE
    # Direct inlet bounds on the enlarged cell and the shifted coordinate.
    md=begin(Dual(a-I((f('1.7')*width).hi),zero)).d.v
    ulimit=min(10000*B,n0*n0*(B//250))
    assert (md-full.decimal_int(pp[0])).lo*15*n0**2>100*B*700+260*ulimit,('shock',str(a))
    dy=I(a.lo,b.hi)-full.YM
    cb=box('-1.82','-1.5')*dy
    delta_b=f('.00000003')+width*85
    cb=cb.widen(delta_b.hi)
    rr=18000*(fm+3)
    err=2*rr*one/n0+sq(rr*one/n0)/200
    sa=75*fm+err
    ac=sa+130*fm+75+f('12.6')*n0
    loss=zero
    mingap=10**100
    mint=10**100
    offset=zero
    for k,(d,ns) in enumerate(full.parts(sh,depth)):
        i=k*N
        if k:assert (hh[i]-hh[i-1])*last==(hh[i+1]-hh[i])*ns
        last=ns
        F=list(map(full.decimal_int,pp[i:i+N+1]))
        G0=list(map(full.decimal_int,hh[i:i+N+1]))
        G=full.times(G0,ratio)
        DS=gas.L/ns
        Fp0=full.elevate(full.diff(F,baseL/ns),N)
        Fp=full.times(Fp0,ratio)
        Gp=full.times(full.diff(G0,DS),ratio)
        Gpp=full.diff(Gp,DS)
        assert max(map(absmax,Fp))*10<=9*n0*B
        assert max(map(absmax,Gp))*10<=4*n0*n0*B
        if k==0:assert Gp[0].hi<=ulimit
        mint=min(mint,min(((v-u)*ratio-sa/(n0*n0)).lo for v,u in zip(G0,Fp0)))
        assert mint>0
        C=[z+cb for z in d['C']]
        H=full.prim(full.mult(C,F),2*DS,loss)
        loss=H[-1]
        W=[1-x for x in H]
        CW=full.mult(C,W)
        assert loss.hi<B//2 and min(x.lo for x in C)>0
        degree=len(CW)-1
        D=full.elevate(Gpp,degree)
        for yy in (a-full.YM,b-full.YM):
            Q=full.addpoly(d['Q'],full.times(d['Qy'],yy))
            V=full.addpoly(d['V'],full.times(d['Vy'],yy))
            V=[v.widen(8*width.hi) for v in V]
            eps=width*(mag(yy-box('0.000000312','0.000000314'))+f('.7')*(1-offset))
            Q=[q.widen(eps.hi) for q in Q]
            U=full.elevate(full.addpoly(full.mult(V,F),full.mult(Q,full.addpoly(Fp,G))),degree)
            for t in (one/(n0*n0),one/(n1*n1) if n1 else zero):
                r=min((u-c-t*(z/2+ac)).lo for u,c,z in zip(U,CW,D))
                mingap=min(mingap,r)
        offset+=one/ns
    return I(mingap),I(mint)

def test():
    import angle_full as full
    import angle_turn as turn
    # Original radius bracket, prior to varying s.
    assert gas.s.lo==f('1.2112648106').lo and gas.s.hi==f('1.2112648108').hi
    assert gas.s.lo==full.s.lo and gas.s.hi==full.s.hi
    gas.prepare()
    SH=full.shapes(13)
    vref=1/gas.nodes[-1].V.v
    assert vref.lo>=f('1.167940312').hi and vref.hi<=f('1.167940314').lo
    Pref=2*gas.nodes[-1].W.v/(R*R)
    bracket=box('1.21126462','1.21126500')
    width=f('.0000002')
    assert absmax(bracket-gas.s)<width.lo
    assert (f('1.7')*width).hi<f('.000005').lo
    assert bracket.lo<gas.s.lo<gas.s.hi<bracket.hi
    assert (Pref-(gas.s-I(bracket.lo))*f('-4.67')).lo>f('2.5064531').hi
    assert (Pref+(I(bracket.hi)-gas.s)*f('-4.67')).hi<f('2.5064514').lo
    reset(bracket)
    assert gas.L.lo>f('.0387').hi and gas.L.hi<f('.03874').lo
    n=len(gas.verify())
    assert n==19
    allr,left,pr=full.checknorms()
    X=propagation(512)
    Pprime=2*X[-1].W.d/(R*R)
    assert Pprime.lo>f('-4.70').hi and Pprime.hi<f('-4.67').lo
    env=envelope(X,width)
    env.update(s=bracket,P_ref=Pref,P_s=Pprime)
    # No crossing at infinity for bounded k.  At y=0 and X=1,
    # the limiting ratio is |(1-v)/(1+v)|.
    v=begin(Dual(zero)).v.v
    assert mag((1-v)/(1+v)).hi<f('.30').lo
    max_integrand=0
    for z in X:
        a=angular(z,Dual(zero),box(0,'3.9'))
        max_integrand=max(max_integrand,(a.b.v/(-a.Q.v).sqrt()).hi)
        assert z.dV.v.lo>0
    assert (I(max_integrand)*gas.L).hi<B
    env.update(radial_ratio=mag((1-v)/(1+v)),gain_upper=I(max_integrand)*gas.L)
    full.dmax(box('1.14999','1.17701'))
    assert full.dmax(f('1.177')).hi<6*B
    full.coverage()
    gaps=[]
    for i,row in enumerate(full.witnesses):
        m,t=moved_witness(row,SH,width,full.L,full)
        assert m.lo>0 and t.lo>0,(i,str(m),str(t))
        gaps.append([m,t])
    env['P_margin']=I(min(v.lo for v,w in gaps))
    env['H_margin']=I(min(w.lo for v,w in gaps))
    shift=(f('1.7')*width).hi
    Y=box('1.16794','1.167941').widen(shift)
    # Bound on the nominal y derivative over the two slightly enlarged endpoints.
    for i in range(16):
        for y in gas.grid('1.14999','1.17701',2):
            pz=full.flux_primitive(y,full.MM,gas.prof(i,16))
            assert pz['dB'].lo>f('-1.82').hi and pz['dB'].hi<f('-1.50').lo
            assert pz['Cw'].hi<f('.3').lo
    rd,out=turn.checkturn((Y,env['MA'],env['Yc']))
    values=[]
    for name,z in [('tube',env),('normal',allr),('left',left),('reaction',pr),
                   ('critical',rd),('endpoint',out)]:
        values.extend([[name,k,str(x)] for k,x in z.items()])
    full.save('angle_tube.tsv',['block','quantity','enclosure_or_bound'],values)
    print('Verified pressure tube:',str(bracket),str(env['MA']))
    return env

if __name__=='__main__':
    test()
