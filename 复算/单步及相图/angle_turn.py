"""Critical-endpoint analytic multiplier, coefficient bounds.
Run through angle_full.py, or directly with Python 3 (no -O).
"""
from angle_normal import *
def qbound(z,ycrit,MA,Y):
    C1=z.C/(z.D*z.r*z.r)
    Q0,_,arr=gas.coeff(z,one,ycrit,MA,Jet)
    Q,_,arr1=gas.coeff(z,one,Y,MA,Jet)
    B0=arr[1][0]-Q0*arr[0][1]
    Bs=arr1[1][0]-Q*arr1[0][1]
    m=z.u*z.u*Y+z.r*z.r
    sig=z.C*z.r*z.r*(z.u/z.r-z.du)*2/(z.D*m*m)
    return NS(**locals())
def deriv_dmax(Y):
    s=gas.s
    x,_=gas.initial(one,Y)
    Q=gas.Cs/(gas.Ds*gas.Ds)*(Y*gas.Vs-1)
    hy=-gas.rs*gas.Cs/gas.Ds*gas.us*gas.delta/(s*s)
    Qy=gas.Cs/(gas.Ds*s*s)
    return (-x[0])*(x[1]*Qy*sq(x[0])-hy*(sq(x[1])+Q*sq(x[0])))/sq(sq(x[1])-Q*sq(x[0]))
def bounds(nt=2048,parameters=None):
    L=gas.L
    if parameters is None:
        Y=box('1.16794','1.167941')
        MA=box('3.8988374','3.8988375')
        yc=1/gas.nodes[-1].V.v
    else:
        Y,MA,yc=parameters
    qc=gas.Cs/(gas.Ds*gas.Ds)*(1-yc*gas.Vs)
    D=deriv_dmax(Y)
    ds=dmax(yc)
    wR=(1-4*qc*sq(ds)).sqrt()
    w=wR
    step=L/nt
    q=zero
    cost=zero
    moment=zero
    prop=zero
    rd={}
    best=f(1000)
    maxratio=zero
    maxG=zero
    assert nt==2048
    for k in range(nt):
        z=radial(gas.prof(nt-k-1,nt),4)
        a=qbound(z,yc,MA,Y)
        p,dp,ddp,dddp=(a.Q0[i]*m for i,m in enumerate((1,1,2,6,24)) if i)
        b,db,ddb,dddb=(a.B0[i]*m for i,m in enumerate((1,1,2,6)))
        qy,dqy,ddqy=a.C1[0],a.C1[1],a.C1[2]*2
        bs,dbs=a.Bs[0],a.Bs[1]
        ps,dps=a.Q[1],a.Q[2]*2
        # t=R-r, q(t)=-Q_0(R-t), and q_t=p.
        assert p.lo>0 and bs.lo>0 and b.lo>0
        qnext=q+step*p
        theta=1-step*p/qnext
        if not k:theta=zero
        assert theta.hi<B and theta.lo>=0
        assert (b/p).hi<60*B
        wbox=I(w.lo,min(B,(w+120*step*b).hi))
        def upd(H,S,i):
            # q^{-i-1/2} integral of S(t) times (i+1/2)p q^{i-1/2}
            if not k:return S,S
            v=theta.sqrt()
            for _ in range(i):v=v*theta
            a,bv=I(v.lo),I(v.hi)
            new=hull(a*H+(1-a)*S,bv*H+(1-bv)*S)
            return hull(H,new),new
        if not k:old=[zero]*4
        v0,o0=upd(old[0],b*wbox/p,0)
        v1,o1=upd(old[1],(db*wbox-(dp+2*sq(b))*v0)/(3*p),1)
        v2,o2=upd(old[2],(ddb*wbox-(4*dp+2*sq(b))*v1-(ddp+6*b*db)*v0)/(5*p),2)
        v3,o3=upd(old[3],(dddb*wbox-(9*dp+2*sq(b))*v2-(5*ddp+10*b*db)*v1
                         -(dddp+6*sq(db)+8*b*ddb)*v0)/(7*p),3)
        old=[o0,o1,o2,o3]
        w=w+2*step*b*v0
        qa=I(q.lo,qnext.hi)+box('0','0.00000032')*qy
        assert v1.lo>0
        g1=3*sq(ps)+2*qa*(dps+2*sq(bs))
        g2=3*ps*bs+2*qa*dbs
        r0=2*qy*v1+dqy*v0+a.sig[0]*wbox
        r1=2*qy*v2+3*dqy*v1+ddqy*v0+a.sig[1]*wbox-2*a.sig[0]*(b+bs)*v0
        measure=2*step/((q.sqrt() if k else zero)+qnext.sqrt())
        # Upper sum for 1/sqrt(q0) from the affine lower bound on this cell.
        cost=cost+measure*wbox*(2*qy*v1+a.sig[0]*wbox)/2
        # For a decrease of k^2/omega^2, the reversed potential increases.
        ef=(2*qy*v1+dqy*v0-2*bs*f('1.82')*18*L)/v1
        gathering(rd,dict(p=p,B=b,Bs=bs,ps=ps,sig=a.sig[0],qp=qy,qpy=dqy,
                          fm=v0,fp=v1,fpp=v2,fppp=v3,F3F1=v3/v1,r0=r0,r1=r1,
                          g1=g1,g2=g2,edge=ef))
        # Small gain bounds for the real cross term.
        tt=step*k
        t2=tt+step
        bhat=bs+f('.000001')
        prop=prop+step*sq(bhat)/(ps-f('.000001'))
        moment=moment+(ps+f('.000001'))*step*(sq(tt)+tt*t2+sq(t2))/3
        if k<30:
            assert ps.hi<f('.026').lo
        else:
            g=(moment+f('.18')*sq(sq(t2)))/(q*sq(tt))
            maxG=I(max(maxG.hi,g.hi))
        if k<nt//8:
            assert absmax(ddp)<1000*B
        else:
            best=I(min(best.lo,(q/sq(t2)).lo))
            maxratio=I(max(maxratio.hi,(qnext/sq(tt)/best).hi))
        q=qnext
    gR=(qc+f('.00000032')).sqrt()*D
    rR=qbound(radial(gas.nodes[-1],4),yc,MA,Y)
    fR=wR*rR.B0[0]/rR.Q0[1]
    g,_=gas.initial(one,Y)
    X0=sq(g[1])-gas.Cs/(gas.Ds*gas.Ds)*(Y*gas.Vs-1)*sq(g[0])
    out=dict(yc=yc,Q_s=qc,dmax=ds,ddmax=D,X0=X0,wR=wR,wS=w,fs=o0,fR=fR,fp_s=o1,fpp_s=o2,
             gR=(gR+cost)/wR/f('.83').sqrt()*f('1.00001'),
             cprop=prop,gmax=maxG,maxratio=maxratio,best=best)
    return rd,out
def checkturn(parameters=None):
    rd,out=bounds(parameters=parameters)
    fc2,fc3=('750000','195000') if parameters is None else ('760000','200000')
    for k,l,h in [('p','.018','.48'),('ps','.0181','.48'),('Bs','.57','1.025'),
                  ('B','.57','1.025'),('sig','1.50','1.82'),('qp','.83','.94'),
                  ('qpy','-3','-2'),('fm','4','18'),('fp','61','2300'),
                  ('fpp','0',fc2),('F3F1','0',fc3)]:
        assert rd[k].lo>f(l).hi and rd[k].hi<f(h).lo,(k,str(rd[k]))
    for k in ('g1','g2','r0','r1'):assert rd[k].lo>0
    assert rd['r0'].hi<4000*B
    assert rd['edge'].lo>f('1.48').hi
    if parameters is None:
        assert out['yc'].lo>f('1.16794030').hi and out['yc'].hi<f('1.16794032').lo
    for k,l,h in [('Q_s','.0085','.0086'),
                  ('dmax','4.4','4.5'),('ddmax','110','120'),('wR','.57','.58'),
                  ('X0','.206','.211'),('fR','17.4','17.6'),('fp_s','61','67'),
                  ('fpp_s','0','2700')]:
        assert out[k].lo>f(l).hi and out[k].hi<f(h).lo,(k,str(out[k]))
    for k,h in [('gR',1800),('cprop','.16'),('gmax','.56'),('maxratio','1.06')]:
        assert out[k].hi<f(h).lo,(k,str(out[k]))
    assert out['best'].lo>5*B
    return rd,out
if __name__=='__main__':
    gas.prepare()
    rd,out=checkturn()
    display(rd);display(out)
