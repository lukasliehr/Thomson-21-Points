"""One-sided residual tests, including their transport under verified graph automorphisms."""
from itertools import product
import json
from verify import C,star,chart,pairs,groups,tree,here,floors

front=json.loads((tree/'advance/final/frontier.json').read_text())
I=tuple(range(21))
f=(0,5,2,9,18,1,6,20,10,3,8,19,14,13,12,15,16,17,4,11,7)
g=(2,1,0,4,3,5,16,7,19,18,11,10,12,15,14,13,6,17,9,8,20)
j=(9,1,18,8,19,14,11,17,3,0,16,6,20,15,5,13,10,7,2,4,12)
maps={3:(I,j),7:(I,f),8:(I,f,g,tuple(f[x] for x in g))}
def move(edge,p):
    return tuple(sorted(p[i] for i in edge))
def checked(case):
    a=chart['permutations'][str(case)]
    b=chart['intervals'][str(case)]
    assert sorted(a)==list(I)
    T={tuple(sorted((a.index(i),a.index(k)))) for i,k in front['cases'][case]['edges']}
    assert len(T)==57 and set(C)<=T
    G=maps[case]
    for p in G:
        assert sorted(p)==list(I)
        assert {move(e,p) for e in T}==T
        assert all(b[i]==b[pairs.index(move(e,p))] for i,e in enumerate(pairs))
        assert all(tuple(p[k] for k in q) in G for q in G)
    return G
def conjunction(terms):
    out={}
    for i,k,v in terms:out[(i,k)]=min(v,out.get((i,k),v))
    return tuple(sorted((i,k,v) for (i,k),v in out.items()))
def absorbs(r,s):
    terms={(i,k):v for i,k,v in s}
    return all((i,k) in terms and terms[i,k]<=v for i,k,v in r)
def minimal(rows):
    a=[]
    for r in sorted(set(rows),key=lambda r:(len(r),-sum(z for i,k,z in r))):
        if not any(absorbs(q,r) for q in a):a.append(r)
    return sorted(a)
def publish(cut):
    assert set((i,k) for i,k,v in cut)==star
    def image(r,p):
        return tuple(sorted((*move((i,k),p),v)for i,k,v in r))
    out={}
    for case in (3,7,8):
        G=checked(case)
        cuts=sorted({image(cut,p) for p in G})
        # A coarser cover suffices if one failed test is used instead of both.
        one={}
        for i,k,v in cut:
            key=min(move((i,k),p) for p in G)
            one[key]=max(one.get(key,v),v)
        short=sorted((i,k,v) for (i,k),v in one.items())
        assert all(any(v<=w and move((i,k),p)==(a,b) for a,b,w in short for p in G) for i,k,v in cut)
        # Extreme branch = a pair maximizing its floor minus its product.
        full={}
        for test in cuts:
            for a,b,v in test:
                full[a,b]=max(full.get((a,b),v),v)
        combined=sorted((i,k,v) for (i,k),v in full.items())
        assert sorted(set(t for row in short for p in G for t in image([row],p)))==combined
        assert all(list(image(combined,p))==combined for p in G)
        rows=[conjunction(row) for row in product(*cuts)]
        keep=minimal(rows)
        assert all(any(absorbs(t,r) for t in keep) for r in rows)
        assert {image(r,p) for r in keep for p in G}==set(keep)
        reps=sorted({min(image(r,p) for p in G) for r in keep})
        assert set(keep)=={image(r,p) for r in reps for p in G}
        print('Case',case,'tests',len(cuts),'raw branches',len(rows),'minimal',len(keep),'representatives',len(reps),'coarse',len(short))
        out[case]={'permutations':G,'tests':cuts,'branches':reps,'coarse':short,'combined':combined}
    assert sum(len(v["coarse"]) for v in out.values())==39
    return out
def thresholds():
    return [(i,j,v*1000) for block,v in zip(groups[:4],floors[:4],strict=True) for i,j in block]
if __name__=='__main__':
    import sys
    out=publish(thresholds())
    text=json.dumps(out,separators=(',',':'))+'\n'
    path=here/'branches.json'
    if sys.argv[1:]==['--export']:path.write_text(text)
    else:assert path.read_text()==text
