"""Independent combinatorial and interval-coverage checks of the published tables.
No floating point numbers are used. Run verify_all.py to also rebuild inputs.
"""
from pathlib import Path
from decimal import Decimal as Q
import csv
DATA=Path(__file__).resolve().parent/'data'
def read(name):
    with (DATA/(name+'.tsv')).open(encoding='utf-8') as f:
        return list(csv.DictReader(f,delimiter='\t'))
def interval(s):return [Q(x) for x in s[1:-1].split(',')]
def cert():
    if not __debug__: raise RuntimeError('Assertions required.')
    a,o=read('many_roots'),read('oxi_roots')
    ii=read('independent_many')
    assert len(a)==len(o)==11 and len(ii)==12 and ii[-1]['case']=='max1'
    for j,(row,rep) in enumerate(zip(a,ii),1):
        assert j==int(rep['case'])
        assert Q(rep['P_prime'])*(-1)**j>0
        assert abs(Q(rep['p_minus_target']))<Q('1e-10')
        for field in ['s','X']:
            assert Q(row[field+'_lo'])<Q(rep[field])<Q(row[field+'_hi'])
    for r in (a,o):
        for j,t in enumerate(r,1):
            assert j==int(t['i']) and Q('1.225')<Q(t['s_lo'])<Q(t['s_hi'])<Q('1.25')
            if j>1:
                assert Q(t['s_hi'])<Q(r[j-2]['s_lo'])
                assert Q(t['X_lo'])>Q(r[j-2]['X_hi'])
            for loc,sign in [('left',(-1)**j),('right',(-1)**(j+1))]:
                L,U=[Q(t['dp_'+loc+'_'+side+'_1e9']) for side in ('lo','hi')]
                assert L<=U and L*sign>0 and U*sign>0
    for t in o:
        assert Q('.50')<Q(t['Y_O_lo'])<=Q(t['Y_O_hi'])<Q('.75')
    for name,ds in [('many_angular',[61,26,16,9,11]),('oxi_angular',[44,29,17,11,7])]:
        rows=read(name)
        assert len(rows)==5
        for i,(t,d) in enumerate(zip(rows,ds),1):
            assert int(t.get('i',t.get('index_X')))==2*i
            assert d*(d+1)<int(t['mu_lo'])<int(t['mu_hi'])<(d+1)*(d+2)
            assert int(t['wall_sign']) in (-1,1)
            if name=='many_angular':
                assert interval(t['physical_response_lo'])[0]>0>interval(t['physical_response_hi'])[1]
                assert int(t['abs_wall_lower_1e-20'])>0
            else:
                assert int(t['l_below'])==d and Q(t['abs_wall_lower'])>0
                assert Q(t['response_left_lo'])>0>Q(t['response_right_hi'])
        print(name, 'full:',[(d+1)**2 for d in ds], 'half:',[(d+1)*(d+2)//2 for d in ds])
    outlets=read('outlet_check')
    assert len(outlets)==22
    assert {(t['model'],int(t['i'])) for t in outlets}=={(n,j) for n in ('serial','oxidizer') for j in range(1,12)}
    assert all(Q(t['p_r_hi'])<0 or Q(t['p_r_lo'])>0 for t in outlets)
    turns=read('turning_levels')
    assert len(turns)==20
    A,O='age','oxygen'
    ends=read('oxi_checks')[0]
    levels={'Pf':(Q(ends['p_lo']),Q(ends['p_hi']))}
    labels={}
    for n in [A,O]:
        group=[t for t in turns if t['network']==n]
        assert len(group)==10
        assert [int(t['index']) for t in group]==list(range(1,11))
        levels[n+'_I']=(Q(group[0]['P_inlet_lo']),Q(group[0]['P_inlet_hi']))
        labels[n]=['Pf']
        for j,t in enumerate(group):
            assert Q(t['s_lo'])>Q('1.225')
            if j: assert Q(t['s_hi'])<Q(group[j-1]['s_lo'])
            for side in ('left','right'):
                assert Q(t['margin_'+side+'_lo'])>0
            key=n+'_'+t['level']
            assert key not in levels
            levels[key]=(Q(t['P_lo']),Q(t['P_hi']))
            labels[n].append(key)
        labels[n].append(n+'_I')
    sequence=sorted(levels,key=levels.get)
    assert len(sequence)==23
    rank={k:i for i,k in enumerate(sequence,1)}
    for x,y in zip(sequence,sequence[1:]):assert levels[x][0]<=levels[x][1]<levels[y][0]
    def stats(n,z):
        """z = twice pressure rank. Odd ranks are open cells."""
        g=[2*rank[v] for v in labels[n]]
        stable=sum(a<z<b for a,b in zip(g,g[1:]))
        positive=sum(b<z<a for a,b in zip(g,g[1:]))
        neutral=sum(z==b for b in g[1:-1])
        assert stable-positive==int(g[0]<z<g[-1])
        assert positive==sum(g[j+1]<z<g[j] for j in (1,3,5,7,9))
        return [stable,positive,neutral,stable+positive+neutral]
    detailed=[]
    for i,key in enumerate(sequence,1):
        pair=[]
        for z in [2*i,2*i+1]:
            for n in [A,O]: pair+=stats(n,z)
        detailed.append([i,key,*levels[key],*pair])
    for t in turns:
        i=rank[t['network']+'_'+t['level']]
        assert i==int(t['merged_rank'])
        for n in [A,O]:
            for z,where in [(2*i,'at'),(2*i+1,'above')]:
                assert int(t[n+'_'+where])==stats(n,z)[-1]
    for n in [A,O]:
        p=Q('2.331')
        z=2*sum(u<p for l,u in levels.values())+1
        assert stats(n,z)==[6,5,0,11]
        for j in range(1,48,2):
            assert (stats(n,j)[3]==11)==(2*max(rank['Pf'],rank[n+'_m1'])<j<2*rank[n+'_M1'])
    with (DATA/'phase_index.tsv').open('w',encoding='utf-8',newline='') as f:
        writer=csv.writer(f,delimiter='\t',lineterminator='\n')
        writer.writerow(['rank','threshold','lo','hi']+[n+'_'+where+'_'+col for where in ['at','above'] for n in [A,O] for col in ['stable','positive','neutral','total']])
        writer.writerows(detailed)
    rm=read('radial_modes');assert len(rm)==6
    for t in rm:
        assert Q(t['error_hi'])<Q('3.08') and Q(t['dminus_hi'])<Q('-4.52') and Q(t['r_end_lo'])>Q('1.25')
    def coverage(rows,left,right):
        assert Q(rows[0]['s_lo'])==Q(left) and Q(rows[-1]['s_hi'])==Q(right)
        for z,y in zip(rows,rows[1:]):assert Q(z['s_hi'])==Q(y['s_lo'])
        assert all(Q(t['s_lo'])<Q(t['s_hi']) for t in rows)
    age=read('agefull')
    # Each rational endpoint is rounded outward separately on 10^-20.
    # Two non-terminating interior cuts overlap by one lattice unit.
    from fractions import Fraction as F
    partition=[(1000,1010,4),(1010,1025,3),(1025,1050,3),(1050,1100,4),(1100,1250,6)]
    ends=[F((k-j)*l+j*r,1000*k) for l,r,k in partition for j in range(k)]+[F(5,4)]
    for i,t in enumerate(age):
        a,b=F(t['s_lo']),F(t['s_hi'])
        assert a<=ends[i]<ends[i+1]<=b
        assert max(ends[i]-a,b-ends[i+1])<F(1,10**20)
    assert len(age)+1==len(ends)
    assert len(age)==20 and sum(int(t['bands']) for t in age)==301
    for key,goal in zip(['threshold','bare','low','mid','high'],['1.78','-.366','-2.82','-.044','-.114']):
        assert max(Q(t[key+'_hi']) for t in age)<Q(goal)
    print('PASS: 20 radius boxes and 301 frequency intervals for the age criterion.')
    real=read('agepositive')
    assert len(real)==len(age)
    for t,v in zip(age,real):
        assert (t['s_lo'],t['s_hi'])==(v['s_lo'],v['s_hi'])
        for key,goal in zip(('bare','G','minus_Gprime','delta','edge','tail','minus_Fprime_0','minus_Fprime_10'),
                            ('.366','.19','.01','.85','.10','.10','.1','.1')):
            assert Q(v[key+'_lo'])>Q(goal)
    print('PASS: eight strict real-axis inequalities in every radial box.')
    rows=read('tube_chains')
    names={'chain','shared','mixture','ser','par'}
    assert {t['network'] for t in rows}==names
    for n in names:
        coverage([t for t in rows if t['network']==n],'1','1.225')
        coverage([t for t in rm if t['network']==n],'1.225','1.25')
    assert all(Q(t['excess_hi'])<Q('-.057') and Q(t['slope_hi'])<Q('-3.66') and Q(t['end_lo'])>=Q('1.25') for t in rows)
    near=read('tube');coverage(near,'1.2','1.25')
    for t in near:
        s=Q(t['s_lo'])
        goal='1' if s<Q('1.225') else '2.25' if s<Q('1.24') else '3' if s<Q('1.249') else '3.5'
        assert Q(t['exit_cap'])>=Q(goal)
        assert max(Q(t['excess0_hi']),Q(t['excess4_hi']))<Q('-.22')
    print('PASS: 23 thresholds, 22 shock brackets, 10 angular brackets,',len(rows),'long-layer boxes,',len(near),'endpoint tests.')
if __name__=='__main__':cert()
