"""Use only price-free local tests. Each alignment is an explicit path and a permutation."""
from single import paths,join,exact,pending,prove,sig,cl,here,sys,json
from collections import Counter
import itertools, lzma,runpy,contextlib,io
f=here/'free.json'
if '--fit' in sys.argv:
    table={}
    for idx in [14,9,29]:
        for path,c in paths(exact[idx],2):table.setdefault(sig(c),[]).append((idx,path,c))
    data=[join(i,a,table,2)for i,a in enumerate(pending)]
    f.write_text(json.dumps(data,separators=(',',':'))+'\n')
data=json.loads(f.read_text());assert len(data)==145 and all(t and t[0]in [9,14,29]for t in data)
prove(data)
print('Price-free alignment counts',Counter(t[0]for t in data))
with contextlib.redirect_stdout(io.StringIO()):
    d=runpy.run_path(str(here.parent/'stationary'/'targets.py'))
assert not any(next(v for v in d['tests']if v['index']==29)['weights'])
cuts={k['tag']:k for k in json.loads((here.parent/'projector/cuts.json').read_text())}
pairs=list(itertools.combinations(range(21),2))
def align(item):
    j,path,q=item
    return [q[a]for a in {14:d['p14'],9:d['p9'],29:list(range(21))}[j]]
def score(item,tag):
    a=align(item)
    assert sorted(a)==list(range(21))
    # Transport the coefficient vector to the target record, in unordered pair order.
    z=[0]*210
    for (i,j),v in zip(pairs,cuts[tag]['linear'],strict=True):z[pairs.index(tuple(sorted((a[i],a[j]))))]=v
    return dict(tag=tag,limit=cuts[tag]['limit'],linear=z,center_to_record=a)
single=json.loads((here/'single.json').read_text())
export=[]
for i,(s,t)in enumerate(zip(single,data,strict=True)):
    r=[score(s,'P'),score(s,'Z')]
    if t[0]!=14:r.append(score(t,{9:'B',29:'29'}[t[0]]))
    export.append(dict(family=i,tests=r))
payload=(json.dumps(export,separators=(',',':'))+'\n').encode()
out=here/'cuts.xz'
if '--fit' in sys.argv:out.write_bytes(lzma.compress(payload))
else:assert lzma.decompress(out.read_bytes())==payload
print('Affine sufficient tests without prices',sum(len(t['tests'])for t in export))
