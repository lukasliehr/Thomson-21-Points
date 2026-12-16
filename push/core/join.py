"""Cross-reference surviving completion families with exact-contact records."""
from index import *
import collections
def refs(label,rows,target):
    res=[]
    for i,src in enumerate(rows):
        m=identify(src,target)
        if m is not None:res.append((i,m[0]))
    print(label,res)
    return res
exactids=refs('Remaining exact graph indices, positions in original list',left,exact)
assert [i for j,i in exactids]==[8,9,10,11,13,14,18,29,30]
six=read('push/force/reduced.g6')
assert len(six)==57
pairs=refs('Original graph indices, final positions in degree-six family list',exact,six)
assert set(i for i,j in pairs)>=set(i for j,i in exactids)
classes=json.loads((here/'classes.json').read_text())
central=[cl.g6(row['graph6'].encode()) for row in classes]
assert len(refs('Central classes, positions in degree-six family list',central,six))==4
print('Degree-six survivors by number of fours',dict(sorted(collections.Counter(sum(len(s)==4 for s in t)for t in six).items())))
one=read('push/one/bits/open.g6')
assert len(one)==88 and all(max(map(len,t))==7 and sum(len(s)==7 for s in t)==1 for t in one)
refs('Original graph indices, positions in one-seven list',exact,one)
refs('Central classes, positions in one-seven list',central,one)
print('One-seven survivors by number of fours',dict(sorted(collections.Counter(sum(len(s)==4 for s in t)for t in one).items())))
