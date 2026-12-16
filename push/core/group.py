"""Small cover by two flips. The proof uses only the listed witnesses of inclusion."""
from atlas import flips,exact,pending,prove,sig,cl,here,sys,json
from collections import Counter
import itertools
if not __debug__:raise SystemExit('enable assertions')
out=here/'groups.json'
if '--fit' in sys.argv:
    data=[{} for _ in pending]
    index={}
    for i,b in enumerate(pending):index.setdefault(sig(b),[]).append(i)
    def match(j,path,a):
        for v in index.get(sig(a),[]):
            if j in data[v]:continue
            q=next(cl.maps(a,pending[v]),None)
            if q is not None:data[v][j]=[j,path,q]
    for j,a in enumerate(exact):
        match(j,[],a)
        for move,b in flips(a):match(j,[move],b)
        for move,b in flips(a):
            for m2,c in flips(b):
                if len(max(c,key=len))<=7 and sum(len(y)==7 for y in c)<=1:match(j,[move,m2],c)
    print('Choice histogram',Counter(len(d)for d in data))
    few={8,9,10,11,13,14,18,29,30}
    print('Already covered by the nine',sum(bool(few&d.keys())for d in data))
    masks=[sum(1<<j for j,d in enumerate(data) if i in d) for i in range(36)]
    full=(1<<len(data))-1
    best=list(range(36));seen={}
    def search(r,sel):
        global best
        if not r:
            if len(sel)<len(best):best=sel
            return
        if len(sel)>=len(best)-1 or seen.get(r,100)<=len(sel):return
        seen[r]=len(sel)
        j=min((i for i in range(len(data))if (r>>i)&1),key=lambda i:len(data[i]))
        for v in sorted(data[j],key=lambda v:-(r&masks[v]).bit_count()):
            search(r&~masks[v],sel+[v])
    search(full,[])
    cover=[min((d[k]for k in best if k in d),key=lambda t:(len(t[1]),t[0]))for d in data]
    out.write_text(json.dumps(cover,separators=(',',':'))+'\n')
    for nm,want in [('near',set()),('both',{9,14})]:
        def key(ids):
            return sum(min(len(d[i][1])for i in ids if i in d)for d in data)
        for k in range(len(want),10):
            good=[q for q in itertools.combinations(sorted(few),k)if want<=set(q) and all(set(q)&d.keys()for d in data)]
            if good:break
        q=min(good,key=key)
        xyz=[min((d[k]for k in q if k in d),key=lambda t:(len(t[1]),t[0]))for d in data]
        (here/(nm+'.json')).write_text(json.dumps(xyz,separators=(',',':'))+'\n')
for nm in ['near','both']:
    c=json.loads((here/(nm+'.json')).read_text())
    assert len(c)==len(pending) and all(t and len(t[1])<=2 for t in c)
    assert all(t[0] in [8,9,10,11,13,14,18,29,30]for t in c)
    if nm=='both':assert {9,14}<={t[0]for t in c}
    prove(c)
    print(nm,sorted(Counter(t[0]for t in c).items()))
c=json.loads(out.read_text());assert len(c)==len(pending) and all(t and len(t[1])<=2 for t in c)
prove(c)
print('Two-flip assignment',sorted(Counter(t[0]for t in c).items()))
