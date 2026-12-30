"""Independent combinatorial reconstruction on open monotone arcs.
Input: threshold identities and pressure enclosures, not the tabulated counts.
No ODE or nonlinear stability assertion is proved here. Only a radial
signature is reconstructed under the sign theorem in the radial paper.
"""
import csv
from fractions import Fraction as F
from pathlib import Path
D=Path(__file__).resolve().parent/'data'
if not __debug__:raise RuntimeError("Run with assertions enabled.")
def check():
    with (D/'phase_index.tsv').open(encoding='utf8') as f:
        rows=list(csv.DictReader(f,delimiter='\t'))
    # Use twice each rank. Odd numbers are entire noncritical gaps.
    ix={r['threshold']:2*(i+1) for i,r in enumerate(rows)}
    assert len(ix)==len(rows)==23
    for i,r in enumerate(rows):
        assert int(r['rank'])==i+1 and F(r['lo'])<=F(r['hi'])
        if i:assert F(rows[i-1]['hi'])<F(r['lo'])
    names=['age','oxygen']
    labels=['stable','positive','neutral','total']
    def path(m):
        return [ix['Pf']]+[ix[m+'_'+k+str(i)] for i in range(1,6) for k in 'Mm']+[ix[m+'_I']]
    paths=[path(m) for m in names]
    assert set().union(*map(set,paths))==set(ix.values())
    # X increases from exit toward inlet. An ascending crossing in X
    # is a descending crossing in shock radius. Neither endpoint counts.
    def signature(v,a):
        assert all((b<c)==(j%2==0) for j,(b,c) in enumerate(zip(v,v[1:])))
        neg=sum(b<a<c for b,c in zip(v,v[1:]))
        pos=sum(c<a<b for b,c in zip(v,v[1:]))
        zero=sum(b==a for b in v[1:-1])
        return [neg,pos,zero,neg+pos+zero]
    output=[]
    for a in range(1,48):
        values=[signature(v,a) for v in paths]
        if a==1:
            assert values==[[0]*4]*2
        else:
            r=rows[a//2-1];k='above' if a%2 else 'at'
            for m,t in zip(names,values):
                for j,x in zip(labels,t):
                    assert int(r['_'.join((m,k,j))])==x,(a,m,j,x)
        output.append([a,'gap' if a%2 else 'exact',*values[0],*values[1]])
    assert [t[0] for t in output if t[5]==t[9]==11]==[23]
    assert F(rows[10]['hi'])<F('2.331')<F(rows[11]['lo'])
    assert output[22][2:]==[6,5,0,11]*2
    with (D/'phase_verify.tsv').open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['position','kind']+[m+'_'+k for m in names for k in labels]);w.writerows(output)
    print('PASS 47 positions x 2 networks, including endpoint exclusions. Shared 11-shock gap at position 23.')
if __name__=='__main__':check()
