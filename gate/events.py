"""Show the four exterior tests or a transported exact branch. Units are millionths."""
import argparse,json
if __package__:
    from .spokes import data,tree,pairs,tests,groups,edges,image,star
else:
    from spokes import data,tree,pairs,tests,groups,edges,image,star

chart=json.loads((tree/'joint/chart.json').read_text())
rows={(row['case'],row['index']):row for row in chart['domains']}
slots={e:i for i,e in enumerate(pairs)}
perms=data['permutations']
transport=[[slots[image(e,p)] for e in pairs] for p in perms]
L={e:f for G,f in zip(groups[:4],tests[-1][1],strict=True) for e in G}

def raw(key,permutation):
    if key is None:return data['envelope']
    return [rows[key]['intervals'][i] for i in transport[permutation]]

def branch(number,key=None,permutation=0):
    e=edges[number]
    b=raw(key,permutation)
    lo,hi=b[slots[e]]
    box=[list(v) for v in b]
    hi=min(hi,L[e])
    for f in L:
        u=slots[f]
        box[u][0]=max(box[u][0],lo+L[f]-L[e])
        hi=min(hi,b[u][1]+L[e]-L[f])
    box[slots[e]][1]=hi
    if any(l>=r for l,r in box):return None
    result=dict(edge=e,floor=L[e],intervals=box,
                relative_lower=[[i,j,L[i,j]-L[e]] for i,j in sorted(L)])
    if key is not None:
        p=perms[permutation]
        row=rows[key]
        tri=set(map(tuple,chart['edges']))
        tri.update(tuple(d[int(k)]) for d,k in zip(chart['choices'],row['word'],strict=True))
        result.update(case=key[0],index=key[1],permutation=permutation,
                      to_record=[row['to_record'][i] for i in p],
                      triangulation=[a for a in pairs if image(a,p) in tri],
                      contacts=[a for a,(l,h) in zip(pairs,b,strict=True) if l>=440000])
    return result

def check():
    assert len(rows)==len(chart['domains'])==63 and len(perms)==8 and set(L)==star
    assert {image(e,p) for e in edges for p in perms}==star
    boxes=[raw(key,i) for i in range(len(perms)) for key in rows]
    assert [[min(l for l,h in z),max(h for l,h in z)] for z in zip(*boxes,strict=True)]==data['envelope']
    for number,e in enumerate(edges):
        first=branch(number)
        count=0
        for key in rows:
            for j in range(len(perms)):
                q=branch(number,key,j)
                if q is None:continue
                count+=1
                assert len(q['triangulation'])==57 and sorted(q['to_record'])==list(range(21))
                assert all(a<=l<h<=b for (l,h),(a,b) in zip(q['intervals'],first['intervals'],strict=True))
                assert all((l>=440000)==(a in q['contacts']) for a,(l,h) in zip(pairs,q['intervals'],strict=True))
        print('PASS. Branch',number,'edge',e,'range',first['intervals'][slots[e]],'nonempty projected rows',count)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('branch',nargs='?',type=int,choices=range(4))
    parser.add_argument('--case',nargs=2,type=int)
    parser.add_argument('--permutation',type=int,choices=range(8),default=0)
    args=parser.parse_args()
    if args.branch is None:check()
    else:
        key=tuple(args.case) if args.case is not None else None
        if key is not None and key not in rows:parser.error('Unrecognized pair of case and index')
        print(json.dumps(branch(args.branch,key,args.permutation)))
