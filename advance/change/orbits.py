"""Enumerate permutations of an individual completed triangulation."""
import itertools
from pathlib import Path
def adj(r):
    assert len(r)==37 and r[0]==84 and r[-1]==10
    A=[set()for _ in range(21)]
    for j in range(21):
        for i in range(j):
            k=j*(j-1)//2+i
            if (r[1+k//6]-63)>>(5-k%6)&1:A[i].add(j);A[j].add(i)
    return A
def edges(r):
    a=adj(r)
    return [(i,j)for i,j in itertools.combinations(range(21),2)if j in a[i]]
def actions(r):
    a=adj(r);e=edges(r)
    sig=lambda i:(len(a[i]),sorted(len(a[j]) for j in a[i]))
    classes=[{j for j in range(21)if sig(i)==sig(j)}for i in range(21)]
    def walk(v,used):
        if len(used)==21:
            p=[v[i]for i in range(21)]
            assert sorted(p)==list(range(21))
            t=[e.index(tuple(sorted((p[i],p[j]))))for i,j in e]
            assert sorted(t)==list(range(57))
            yield t;return
        choice,i=min(((classes[i]-used,i) for i in range(21) if i not in v),key=lambda q:(len(q[0]),-len(a[q[1]]&v.keys())))
        for j in sorted(choice):
            if all((k in a[i])==(z in a[j])for k,z in v.items()):
                yield from walk({**v,i:j},used|{j})
    return list(walk({},set()))
def orbits(r):
    g=actions(r)
    out={}
    for i in range(57):
        ob=sorted({t[i]for t in g})
        if ob[0]==i:out[i]=ob
    assert sorted(j for v in out.values()for j in v)==list(range(57))
    return out
if __name__=='__main__':
    rows=(Path(__file__).resolve().parents[1]/'compact/open.g6').read_bytes().splitlines(keepends=True)
    total=0
    for i,r in enumerate(rows):
        O=orbits(r)
        print(i,len(actions(r)),len(O));total+=len(O)
    print(total)
def pentagons(r,fixed):
    E=edges(r);a=adj(r);G=actions(r)
    result={}
    for j,k in itertools.combinations([t for t in range(57)if not fixed[t]],2):
        vs=set(E[j]+E[k])
        if len(vs)!=3 or not all(v in a[u]for u,v in itertools.combinations(vs,2)):continue
        rep=min(tuple(sorted((v[j],v[k]))) for v in G)
        if rep!=(j,k):continue
        rim=set()
        for edge in [E[j],E[k]]:
            A,B=edge
            for z in a[A]&a[B]:
                for b in [A,B]:rim.add(E.index(tuple(sorted((b,z)))))
        rim-={j,k}
        assert len(rim)==5
        result[rep]=sorted(rim)
    return result
