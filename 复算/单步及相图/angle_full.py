"""Strict polynomial certificates for the critical oblique sectors.
Run without -O. No optimizer is used by this independent verifier.
"""
from angle_normal import *
from angle_witness import witnesses,SCALE
from angle_turn import checkturn

def addpoly(a,b):
    assert len(a)==len(b)
    return [x+y for x,y in zip(a,b)]
def times(a,x):return [v*x for v in a]
def diff(a,L0):
    return [(v-u)*(len(a)-1)/L0 for u,v in zip(a,a[1:])]
def prim(a,L0,C):
    v=[C]
    for x in a:v.append(v[-1]+L0*x/len(a))
    return v
def mult(a,b):
    n,m=len(a)-1,len(b)-1
    v=[zero]*(n+m+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]+=x*y*(comb(n,i)*comb(m,j))
    return [x/comb(n+m,k) for k,x in enumerate(v)]
def elevate(a,d):
    assert d>=len(a)-1
    return mult(a,[one]*(d+2-len(a)))
def halves(a):
    left,right=[a[0]],[a[-1]]
    while len(a)>1:
        a=[(u+v)/2 for u,v in zip(a,a[1:])]
        left.append(a[0]);right.append(a[-1])
    return left,right[::-1]
def parts(z,depth):
    for j in range(depth):
        w={k:halves(v) for k,v in z.items()}
        yield {k:v[0] for k,v in w.items()},1<<(j+1)
        z={k:v[1] for k,v in w.items()}
    yield z,1<<depth
def decimal_int(x):
    assert B%SCALE==0
    return I(x*(B//SCALE))
def witness(row,sh):
    a,b,n0,n1,N,depth,p,h=row
    assert len(p)==len(h)==N*(depth+1)+1
    assert n0>=320 and (not n1 or n1>n0)
    assert f(a).lo>=f('1.15').lo and f(b).hi<=f('1.177').hi
    fm=7 if n0<=5000 else 25
    assert min(p)>=0 and max(p)<=fm*SCALE
    assert h[0]>=0 and max(map(abs,h))*10<=9*n0*SCALE
    assert p[-1]*100>=35*SCALE
    assert (dmax(f(a))-decimal_int(p[0])).lo*15*n0**2>100*B*700+260*min(10000*B,n0**2*(B//250))
    upper_b=box('-1.82','-1.5')*(box(a,b)-YM)
    rr=18000*(fm+3)
    err=2*rr*one/n0+sq(rr*one/n0)/200
    sa=75*fm+err
    ac=sa+130*fm+75+f('12.6')*n0
    loss=zero
    mingap=10**100
    mint=10**100
    for k,(d,ns) in enumerate(parts(sh,depth)):
        i=k*N
        if k:assert (h[i]-h[i-1])*last==(h[i+1]-h[i])*ns
        last=ns
        F=list(map(decimal_int,p[i:i+N+1]))
        G=list(map(decimal_int,h[i:i+N+1]))
        DS=L/ns
        Fp=elevate(diff(F,DS),N)
        Gp=diff(G,DS)
        Gpp=diff(Gp,DS)
        assert max(map(absmax,Fp))*10<=9*n0*B
        assert max(map(absmax,Gp))*10<=4*n0*n0*B
        if k==0:assert Gp[0].hi<=min(10000*B,n0*n0*(B//250))
        mint=min(mint,min((v-u-sa/(n0*n0)).lo for v,u in zip(G,Fp)))
        assert mint>0
        C=[z+upper_b for z in d['C']]
        H=prim(mult(C,F),2*DS,loss)
        loss=H[-1]
        W=[1-x for x in H]
        CW=mult(C,W)
        assert loss.hi<B//2 and min(x.lo for x in C)>0
        degree=len(CW)-1
        D=elevate(Gpp,degree)
        for yy in (f(a)-YM,f(b)-YM):
            Q=addpoly(d['Q'],times(d['Qy'],yy))
            V=addpoly(d['V'],times(d['Vy'],yy))
            U=elevate(addpoly(mult(V,F),mult(Q,addpoly(Fp,G))),degree)
            for t in (one/(n0*n0),one/(n1*n1) if n1 else zero):
                r=min((u-c-t*(z/2+ac)).lo for u,c,z in zip(U,CW,D))
                mingap=min(mingap,r)
                assert mingap>0,(a,b,k,str(I(mingap)))
    return [a,b,n0,n1 or 'inf',N,depth,str(I(mingap)),str(I(mint))]

def coverage():
    # For every open rectangle between breakpoints check containment
    # in the closed witness rectangles or in the remaining central band.
    rows=[(f(a).lo,f(b).hi,n0,n1 or 10**100) for a,b,n0,n1,*_ in witnesses]
    rows.append((f('1.16794').lo,f('1.167941').hi,400000,10**100))
    vv=sorted({v for a,b,n0,n1 in rows for v in (a,b)})
    ww=sorted({w for a,b,n0,n1 in rows for w in (n0,n1)})
    assert vv[0]==f('1.15').lo and vv[-1]==f('1.177').hi and ww[0]==320
    for i,j in zip(vv,vv[1:]):
        for l,r in zip(ww,ww[1:]):
            assert any(a<=i and b>=j and n0<=l and n1>=r for a,b,n0,n1 in rows)
    dmax(box('1.15','1.177'))
    assert dmax(f('1.177')).hi<6*B

def checknorms():
    allr,left=test(16,2,6)
    for k,v in dict(T='4.5',K=18000,S='1.05',Dt=13,V=7,Vp=130,B2=75,Q='.031').items():
        assert absmax(allr[k])<f(v).lo,(k,str(allr[k]))
    assert allr['B'].lo>0
    for k,v in dict(W1=20,X1=45,Zt2=5,P2='5.2',U=13).items():
        assert absmax(left[k])<f(v).lo
    assert left['U'].lo>0 and left['X0'].lo>f('.15').hi
    rd=primitive_test(16,2)
    assert rd['ratio'].lo>0 and rd['Cw'].lo>0
    assert rd['dB'].lo>f('-1.82').hi and rd['dB'].hi<f('-1.5').lo
    return allr,left,rd

def save(name,heads,data):
    loc=Path(__file__).resolve().parent/'data'/name
    loc.parent.mkdir(exist_ok=True)
    with loc.open('w',encoding='utf-8',newline='') as file:
        ts=csv.writer(file,delimiter='\t',lineterminator='\n')
        ts.writerow(heads)
        ts.writerows(data)
def verify():
    allr,left,rd=checknorms()
    coverage()
    sh=shapes(13)
    polys=[witness(row,sh) for row in witnesses]
    rdt,out=checkturn()
    save('angle_full.tsv',['y0','y1','n0','n1','degree','depth',
                           'pressure_margin_lower','velocity_margin_lower'],polys)
    lines=[]
    for name,items in [('normal',allr),('inlet',left),('reaction',rd),
                       ('endpoint_weights',rdt),('small_sector',out)]:
        lines.extend([[name,k,str(v)] for k,v in items.items()])
    save('angle_constants.tsv',['block','quantity','enclosure_or_bound'],lines)
    print('All angular certificates verified:',len(polys),'polynomial rows and',
          len(lines),'coefficient checks.')
if __name__=='__main__':
    verify()
