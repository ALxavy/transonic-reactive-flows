"""Build a self-contained phase reader from the certified combinatorial table."""
from pathlib import Path
import csv,html,json
from decimal import Decimal
P=Path(__file__).resolve().parent
with (P/'data/phase_index.tsv').open(encoding='utf8') as f:
    data=list(csv.DictReader(f,delimiter='\t'))
assert len(data)==23
rows=[]
def val(t,n,k):
    return [int(t[n+'_'+k+'_'+v]) for v in ['stable','positive','neutral','total']]
for i,t in enumerate(data):
    assert i==0 or Decimal(data[i-1]['hi'])<Decimal(t['lo'])
    name=t['threshold']
    if i==0:rows.append(['低于第一阈值','下方外区间',[0]*4,[0]*4])
    for k in ('at','above'):
        a,b=val(t,'age',k),val(t,'oxygen',k)
        assert sum(a[:3])==a[3] and sum(b[:3])==b[3]
        if k=='at':
            label='阈值 '+str(i+1)+'  ·  '+name
            note='临界压力的包围区间  ['+t['lo']+', '+t['hi']+']'
        elif i+1<len(data):
            label=name+'  <  P  <  '+data[i+1]['threshold']
            note='区间内可取 P = '+str((Decimal(t['hi'])+Decimal(data[i+1]['lo']))/2).rstrip('0')
        else:
            label='高于最后阈值'
            note='上方外区间'
        rows.append([label,note,a,b])
assert len(rows)==47 and rows[22][2][-1]==rows[22][3][-1]==11
page="""<!doctype html><html lang="zh-CN"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>23 个阈值下的径向激波解数</title>
<style>
*{box-sizing:border-box}body{margin:0;background:#f4f6f4;color:#122e41;font-family:'Microsoft YaHei',sans-serif;font-size:16px}main{max-width:970px;margin:auto;padding:clamp(16px,4vw,42px)}small,footer,p{color:#456270;line-height:1.7}h1{font-size:clamp(24px,4.8vw,40px);margin:.35em 0}h2{font-size:clamp(17px,3vw,25px);margin:10px 0;overflow-wrap:anywhere}section{background:white;padding:clamp(14px,3vw,30px);margin:20px 0;border-top:3px solid #007367}button,input{cursor:pointer}button{font:inherit;background:#122e41;color:white;border:0;padding:10px 14px;border-radius:4px}button:disabled{opacity:.4}input{width:100%;height:30px;accent-color:#007367}nav{display:flex;gap:10px;flex-wrap:wrap;justify-content:space-between}output{padding:8px 0;display:block;overflow-wrap:anywhere}#chart{height:178px;display:grid;grid-template-columns:repeat(47,1fr);align-items:end;gap:clamp(0px,.3vw,4px);border-bottom:1px solid #9db4b7;margin:15px 0}.pair{height:100%;display:flex;gap:1px;align-items:end}.pair i{width:50%;background:#007367}.pair i+i{background:#a74b29}.pair.sel{background:#fbe9bf;outline:2px solid #b37315}.models{display:grid;grid-template-columns:1fr 1fr;gap:20px}article{padding:3px 0;border-top:1px solid #dce4e7}b{font-size:2.4rem;font-variant-numeric:tabular-nums}strong{font-size:1.08em}article:first-child,.g{color:#007367}article+article,.o{color:#a74b29}footer{font-size:14px}#level{font-variant-numeric:tabular-nums;overflow-wrap:anywhere}button:focus-visible,input:focus-visible{outline:3px solid #c48221} @media(max-width:600px){.models{grid-template-columns:1fr}body{font-size:14px}#chart{height:130px}}
</style><main><small>反应流与跨声速激波　 /　 定常解数与径向稳定性</small><h1>同一个背压，两套 88 步反应网络</h1>
<p>从低到高逐一查看 23 个阈值和它们分出的 24 个开区间。横向按顺序等距排列，实际压力间隔不等。每对柱表示两个网络在该处的径向单激波总数，最高为 11。</p>
<section><strong class="g">左柱　年龄模型</strong>　　 <strong class="o">右柱　共享氧化剂</strong>
<div id="chart" aria-hidden="true"></div>
<label for="idx">沿背压增大方向选择位置</label>
<input id="idx" type="range" min="0" max="46" value="22" step="1">
<nav><button id="prev">上一个</button><button id="center">共同十一解区</button><button id="next">下一个</button></nav>
<output aria-live="polite"><h2 id="level"></h2><small id="note"></small><div id="models" class="models"></div></output>
</section><footer>临界点处按该压力的精确身份计数，显示的小数区间只用于包围它。中性表示零模态，未由此推出非线性稳定。表中增长指存在正实径向特征值。非径向扰动另见三维稳定性研究稿。<br>数据取自 phase_index.tsv。M、m 分别标记极大与极小，Pf 和 I 标记端点压力。仅计管内单激波。</footer></main>
<script>
const rows=DATA,el=x=>document.getElementById(x),idx=el('idx');
const bars=rows.map(r=>{let pair=document.createElement('div');pair.className='pair';for(let m of [2,3]){let col=document.createElement('i');col.style.height=r[m][3]*100/11+'%';pair.append(col)}el('chart').append(pair);return pair});
function show(i){i=Math.max(0,Math.min(rows.length-1,i));idx.value=i;let r=rows[i];el('level').textContent=(i+1)+' / 47　'+r[0];el('note').textContent=r[1];el('prev').disabled=i==0;el('next').disabled=i==46;bars.forEach((p,j)=>p.className='pair'+(i==j?' sel':''));el('models').innerHTML=[2,3].map(j=>'<article><h2>'+(j==2?'年龄模型':'共享氧化剂')+'</h2><b>'+r[j][3]+'</b> 个解<p>径向稳定 '+r[j][0]+'　增长 '+r[j][1]+'　中性 '+r[j][2]+'</p></article>').join('')}
idx.oninput=()=>show(+idx.value);el('prev').onclick=()=>show(+idx.value-1);el('next').onclick=()=>show(+idx.value+1);el('center').onclick=()=>show(22);show(22);
</script></html>"""
(P/'phase-reader.html').write_text(page.replace('DATA',json.dumps(rows,ensure_ascii=False)),encoding='utf8')
print('PASS 47 phases, 94 count identities')
