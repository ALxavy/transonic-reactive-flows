"""Rational checks of the explicit acoustic bootstrap, including all 16 B entries.
Uses the directed 144-bit arithmetic in primitive_check; no external packages.
These estimates are for the plateau linearization only. They are not a
standalone proof of the angular or nonlinear estimates.
"""
from primitive_check import box as Q, supersonic, DATA, N, up, down
from fractions import Fraction as F
import csv
if not __debug__:raise RuntimeError('Assertions must be enabled')
def check():
    rows=[]
    def save(k,z):
        rows.append([k]+z.ends())
    def lt(z,c):
        return max(z.h,-z.l)<down(c)
    S=Q('1.21126462','1.21126500')
    K=Q('0.99994','1.00006')
    U=supersonic(S)
    assert U.inside('2.20853','2.20854')
    save('U',U)
    U=Q('2.20853','2.20854')
    us=Q('1.5')/U
    Cs=(9-us*us)/5
    cs=Q('1.3068','1.3069')
    assert (Q('1.3068')*Q('1.3068')).h<Cs.l and (Q('1.3069')*Q('1.3069')).l>Cs.h
    rs=2/(S*S*us)
    C0=(9-U*U)/5;ds=(U-us)*6/7
    den=Q('.4')*U*U+2*C0
    rhoV=-8*Q('2.4')*C0/(S*S*den*den)
    uV=2*(1+C0/(U*U))/Q('2.4')
    pV=-4*rs*us/Q('2.4')
    flux=-2*(U-us)/S
    w0=-us*flux/ds-2*K/(7*us*ds)
    P0=2*(flux-w0)/(S*S)
    q0=-rs*w0/us
    a=(P0-rs*cs*w0,P0+rs*cs*w0,q0-P0/Cs,-1/us)
    d=(pV-rs*cs*uV,pV+rs*cs*uV,rhoV-pV/Cs,Q(0))
    for i,(z,t) in enumerate(zip(a,['7.38','2.20','.115','1.473'])):
        save('a'+str(i),z)
        assert lt(z,t),(i,z,t)
    for i,(z,t) in enumerate(zip(d,['4.83','.284','.499','0.00001'])):
        save('d'+str(i),z)
        assert lt(z,t),(i,z,t)
    assert d[0].inside('-4.83','-4.82') and d[3].h==d[3].l==0
    wt=[1,4,4,4]
    assert all(lt(w*z,9) for w,z in zip(wt,a))
    assert all(lt(w*z,'4.84') for w,z in zip(wt,d))
    # Invariant box by continuation. The lower bound on Y follows
    # by integrating Y' >= -2.501/0.62 until a first exit.
    assert (Q('1.25')-S).h<down('.039') and (Q('2.5')*K).h<down('2.501')
    u=Q('.62','.68');r=Q('1.21','1.25')
    Y=Q(1)-Q('0','0.039')*Q('2.501')/Q('.62')
    assert (K*Y).inside('.84','1.001')
    C0=(9+Q('.8')*(1-Y)-u*u)/5
    assert C0.inside('1.707','1.749')
    C=Q('1.707','1.749'); c=Q('1.306','1.323');h=Q('.84','1.001')
    assert (Q('1.306')*Q('1.306')).h<C.l and (Q('1.323')*Q('1.323')).l>C.h
    D=C-u*u
    du=(Q('.4')*h-2*u*C/r)/D
    save('du',du)
    assert du.inside('-1.31','-.94') and (us+du*Q('0','.039')).inside('.62','.68')
    assert lt(2*c/D,'3.22') and lt(1/u+1/(c-u),'3.22')
    rho=2/(r*r*u);A=(Q('.4')*h-2*u*u*u/r)/D
    Cp=Q('.4')*(h/u-u*du);rp=-rho*A/u;pp=-rho*u*du
    rc=rho*c;rcp=rp*c+rho*Cp/(2*c)
    M=[['3.93','4.50','2.05','3.53'],['.92','.53','1.05','1.15'],
       ['.89','.97','.41','2.09'],['.53','.53','0','0']]
    for j in range(4):
        zm,zp,e,nu=[Q(int(i==j)) for i in range(4)]
        P=(zm+zp)/2;w=(zp-zm)/(2*rc);q=e+P/C
        fp=-pp*w-Q('1.4')*A*P-2*rho*C*w/r+Q('.4')*h*(q-Q('2.5')*rho*K*nu)
        fu=-du*w+pp*q/(rho*rho)
        bm=(rc*fu-fp)/(c-u)-rcp*w
        bp=(fp+rc*fu)/(u+c)+rcp*w
        be=(-rp*w-A*q-(fp+2*rho*C*w/r)/C+u*Cp*P/(C*C))/u
        bn=-w/(u*u)
        for i,b in enumerate([bm,bp,be,bn]):
            save('B'+str(i)+str(j),b)
            assert max(-b.l,b.h)<=down(M[i][j]),(i,j,b,M[i][j])
    for i,row in enumerate(M):
        t=sum(F(v)*wt[i]/wt[j] for j,v in enumerate(row))
        assert t<F('7.1')
        save('weighted_bound_'+str(i),Q(t))
    dt=F('.039');z=F('7.1')*dt
    # exp(z) <= 1+z+(z^2/2)/(1-z/3), for 0 <= z < 3.
    assert 1+z+z*z/(2*(1-z/3))<F('1.33')
    assert F('1.33')*9==F('11.97')
    assert F('1.33')*(F('4.84')+dt*F('3.22')*F('11.97'))<F('8.46')
    assert (z+F(1,4))*F('8.46')<F('4.46')
    assert F('-4.82')+F('4.46')==F('-.36')
    with (DATA/'rough_check.tsv').open('w',newline='',encoding='utf8') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['quantity','lower','upper']);w.writerows(rows)
    print('PASS, 8 shock traces, 16 B entries and 4 weighted bounds, real-part margin 0.36')
if __name__=='__main__': check()
